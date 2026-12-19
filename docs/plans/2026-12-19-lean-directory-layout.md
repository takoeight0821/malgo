# Lean の慣習に沿ったディレクトリ構成

Date: 2026-12-19

## Context

malgo の Lean ソースは、Lake の標準的なパッケージ構成にすでに沿っている。[`Main.lean`](../../Main.lean) は実行ファイルのルートであり、[`Malgo.lean`](../../Malgo.lean) と `Malgo/` はライブラリのルートと階層化されたモジュールを構成している。Lean のモジュール名とファイルパスも `Malgo.Driver` と `Malgo/Driver.lean` のように対応している。

一方、整理の余地がある箇所が三つある。

1. [`Main.lean`](../../Main.lean) は 410 行あり、CLI の引数解析と各サブコマンドの処理を持っている。Lean のプロジェクトガイドが示す構成では、CLI のエントリーポイントはライブラリの機能を呼び出す薄い層として保つ。
2. CLI は [`test/Test/Fingerprint.lean`](../../test/Test/Fingerprint.lean) の `Test.Fingerprint` モジュールを import している。このモジュールは IR の fingerprint 計算を定義しており、CLI とテストの両方が必要とするライブラリ機能をテスト用モジュールに置いている。
3. `test/Malgo/` は Lean モジュールではなく、エラー診断や lint の検査に使う `.mlg` 入力データを置いている。現在の README は、このディレクトリを Lean のテストモジュールとして説明している。

Lake の設定では `testDriver` に実行ファイルを指定し、`test/` をテスト用ソースルートとして `Test.*` モジュールだけを対象にしている。この構成は Lake がサポートする使い方である。`test/testcases/` はバックエンドや self-hosting のコーパスであり、複数のスクリプトが明示的なパスと列挙規則を使うため、別用途の fixture と一緒に移動しない。

参考資料:

- [Starting a Project — Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/Hello___-World___/Starting-a-Project): `lake new` が生成する `Main.lean`、ライブラリルート、モジュール階層の説明。
- [Lake reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/): ライブラリ、実行ファイル、test driver の設定と役割の説明。
- [Setting up linting and testing for your Lean project — mathlib4 wiki](https://github.com/leanprover-community/mathlib4/wiki/Setting-up-linting-and-testing-for-your-Lean-project): `testDriver` とテスト用 Lean モジュール群の構成例。

## Design Choices

### Lake の標準的なルート配置を維持する

`src/` への一括移動は行わない。現状の `Malgo.lean` と `Malgo/` は Lake の既定のモジュール配置に合い、`Main.lean` も実行ファイルのルートとして認識されている。移動だけを目的にパスや Lake 設定を変える利点は小さく、`lake new` の標準配置とも異なる。

### CLI の実装を `Malgo.Cli` に分離する

CLI の処理を `Malgo/Cli.lean` に移し、ルートの `Main.lean` には `Malgo.Cli.run` を呼び出す `main` だけを残す。`Malgo.Cli` はライブラリ API を利用し、`Malgo.lean` の集約 import には含めない。これにより、`Malgo.Cli` が `Malgo` を import しても循環依存を作らない。

### IR fingerprint をテスト用モジュールから製品モジュールへ移す

計算機能を `Malgo/Debug/Fingerprint.lean` に置き、`Malgo.lean` から import する。CLI とテストの両方が `Malgo.Debug.Fingerprint` を利用する。既存の `Test.Fingerprint` は fingerprint の `#guard` 検査を保持するテストモジュールとし、製品コードをテスト用名前空間から import する依存をなくす。fingerprint の出力形式と golden ファイルは変更しない。

### テスト入力データを Lean テストモジュールから分ける

`test/Malgo/` の `.mlg` ファイルを `test/fixtures/malgo/` 以下へ移す。分類は `infer-errors/`、`lint/`、`parser-errors/`、`rename-errors/` とする。`test/Test/` には Lean のテストコードだけを残し、Lake の `Test.+` glob は維持する。

`test/testcases/` はバックエンド間で共有する実行コーパスとして現状のまま残す。これにより、コーパスを対象にする golden、self-hosting、lint の列挙規則を変えずに、専用 fixture と一般コーパスを区別できる。`.golden/` もテスト出力として現状の場所に残す。

## Implementation Plan

### Task 1: IR fingerprint をライブラリへ移す

- **Goal**: CLI とテストが共有する fingerprint 機能を `Malgo` ライブラリ内に置く。
- **Scope**: `test/Test/Fingerprint.lean`、新しい `Malgo/Debug/Fingerprint.lean`、`Malgo.lean`、`Main.lean`、`test/Test/Main.lean`。
- **Dependencies**: none
- **Steps**:
  1. fingerprint の計算と rendering を `Malgo/Debug/Fingerprint.lean` に移し、名前空間を `Malgo.Debug.Fingerprint` にする。
  2. `Malgo.lean` から新しいモジュールを import する。
  3. `Test.Fingerprint` を新しいライブラリモジュールの `#guard` 検査に限定する。
  4. CLI とテストの呼び出しを `Malgo.Debug.Fingerprint` に変更する。
- **Verification**: `mise run test` を実行し、fingerprint の golden 出力に差分がないことを確認する。

### Task 2: CLI をライブラリモジュールに分離する

- **Goal**: ルートの実行ファイルを薄い entry point にし、CLI の処理を名前付きモジュールへ整理する。
- **Scope**: `Main.lean`、新しい `Malgo/Cli.lean`。
- **Dependencies**: Task 1
- **Steps**:
  1. `namespace Malgo.Cli` の実装を `Malgo/Cli.lean` に移す。
  2. `Malgo.Cli` を `Malgo.Debug.Fingerprint` から fingerprint 機能を利用するようにする。
  3. `Main.lean` を `Malgo.Cli` の `run` を呼び出す entry point にする。
  4. `Malgo.lean` から `Malgo.Cli` を import しないようにし、依存の循環を防ぐ。
- **Verification**: `mise run build` と `scripts/cli-gate.sh` を実行する。CLI の help、正常系、エラー時の終了コードが従来どおりであることを確認する。

### Task 3: 専用の Malgo fixture を分離する

- **Goal**: Lean のテストモジュールと `.mlg` の検査データをディレクトリで区別する。
- **Scope**: `test/Malgo/`、新しい `test/fixtures/malgo/`、`test/Test/Main.lean`、`scripts/cli-gate.sh`、path を含む golden files。
- **Dependencies**: none
- **Steps**:
  1. `.mlg` fixture を `test/fixtures/malgo/{infer-errors,lint,parser-errors,rename-errors}/` に移す。
  2. `test/Test/Main.lean` と `scripts/cli-gate.sh` 内の fixture パスと説明を新しい配置に合わせる。
  3. fixture を `test/testcases/` や lint 対象へ加えず、現在の検査対象の境界を維持する。
  4. 診断に含まれる fixture のパスだけを対応する golden に反映し、診断内容は変えない。
- **Verification**: `mise run test` と `scripts/cli-gate.sh` を実行する。すべての専用 fixture が対応する検査で読み込まれ、診断内容が変わっていないことを確認する。

### Task 4: ディレクトリ案内を更新する

- **Goal**: 現状の Lean モジュール、CLI、test fixture、実行コーパスの役割を README と開発者向け案内で正しく説明する。
- **Scope**: `README.md`、`AGENTS.md`。`CLAUDE.md` は `AGENTS.md` への symlink のため、別途編集しない。
- **Dependencies**: Tasks 1–3
- **Steps**:
  1. README の `test/Malgo/` を Lean テストコードとする説明を削除し、新しい `test/fixtures/malgo/` の役割を書く。
  2. `Main.lean`、`Malgo/Cli.lean`、`Malgo/Debug/Fingerprint.lean`、`test/Test/`、`test/fixtures/`、`test/testcases/` の関係を記載する。
  3. `AGENTS.md` の Project Structure を同じ区分に合わせる。
- **Verification**: README と `AGENTS.md` のパスが実際のディレクトリと一致し、削除済みの `test/Malgo/` を案内しないことを確認する。

## Verification

全タスクの完了後に次を実行する。

1. `mise run build` で production library と CLI をビルドする。
2. `mise run test` で Lean の test driver と golden suite を実行する。
3. `scripts/cli-gate.sh` で CLI の実行時契約を確認する。
4. `scripts/lint-sources.sh examples/malgo test/testcases runtime/malgo` で現在の source lint 対象を確認する。
5. `rg 'Test\.Fingerprint' Main.lean Malgo` と `rg 'test/Malgo/(InferSpec|LintSpec|ParserSpec|RenameSpec)/(errors|cases)/' Main.lean Malgo test/Test scripts README.md AGENTS.md` を実行し、旧 module と fixture path への不要な参照が残っていないことを確認する。
6. fingerprint の golden に差分がなく、その他の golden の差分が移動後の fixture パスだけであることを確認する。

## Risks

| Risk | Mitigation |
|------|------------|
| CLI の移動時に import 依存の循環が生じる | `Malgo.lean` は `Malgo.Cli` を import せず、`Main.lean` が `Malgo.Cli` を呼び出す方向に固定する |
| fixture の移動でテストが別のデータを読む、または fixture が未検査になる | パスを `test/Test/Main.lean` の各専用 gate と同時に更新し、`mise run test` を実行する |
| 専用 fixture が一般 corpus や lint の対象に混入する | `test/testcases/` を変更せず、lint script の引数にも `test/fixtures/` を追加しない |
| fingerprint の移動で出力の parity が変化する | 実装と golden を変更せずに移し、golden suite の出力差分を確認する |
| fixture path を含む診断 golden が古いパスのまま残る | 更新対象を path を表示する 22 件に限定し、診断文と fingerprint golden を変更しない |
