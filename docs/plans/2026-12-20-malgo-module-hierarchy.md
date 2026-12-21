# Malgo モジュール階層の整理

Date: 2026-12-20

## Context

Malgo の Lean ソースは、ファイルパスとモジュール名を一致させる構成になっている。
例えば、`Malgo/Backend/Zig/Emit.lean` は `Malgo.Backend.Zig.Emit` を定義し、
`Malgo.lean` はライブラリの公開面を import するルートモジュールとして機能する。

現状では、主要な部分はすでに次の名前空間へ分類されている。

- `Malgo.Frontend` 相当: `Syntax`、`Parser`、`Rename`
- `Malgo.Analysis` 相当: `Infer`
- `Malgo.Sequent` と `Malgo.Sequent.Core`: 中間表現と変換
- `Malgo.Backend`: Scheme、Zig、Go
- `Malgo.Query`: query database と engine
- `Malgo.Debug`、`Malgo.Lint`、`Malgo.Data`: 開発・診断用モジュール

一方、次の点で階層の見つけやすさが揃っていない。

- 基盤、フロントエンド、パイプライン、ツールが `Malgo/` の直下に混在する。
- 名前空間の深さがモジュールの役割に対して不統一である。
- `Malgo.lean` が複数の層の import を同じリストへ並べる。
- `buildInterface` のような共通処理が複数のモジュールへ重複して存在する。
- `Query.lean` は database、interface、invalidat​​ion に関する責務を同一ファイルへ集約する。
- 大型モジュールは、フェッチ、変換、証明、unit check などの論理領域を一つの名前空間で保持する。

目的は、コマンドの挙動、IR、診断、公開 API を変えずに、
ソースコードを役割ごとに追いやすくすることである。

## Design Choices

### 既存の主要名前空間を維持する

`Malgo.Sequent`、`Malgo.Backend`、`Malgo.Parser`、`Malgo.Rename`、
`Malgo.Infer`、`Malgo.Query`、`Malgo.Debug`、`Malgo.Lint` を既存の階層として維持する。
広範囲の名前変更は、import の変更量と互換性リスクに対して得られる利点が小さい。

### Malgo/直下を基盤モジュールのみに限定する

基盤モジュールは、役割ごとに次のディレクトリへ分類する。

```text
Malgo/
├── Core/             基盤型・共通ユーティリティ
├── Syntax/           AST と構文拡張
├── Parser/
├── Rename/
├── Elaborate/
├── Infer/
├── Sequent/
├── Query/
├── Backend/
├── Driver.lean       パイプラインの組み立て
├── Cli.lean          CLI の entry point
├── Debug/
├── Lint/
└── Data/
```

基盤候補は、`Doc`、`Features`、`Id`、`Interface`、`Module`、`Monad`、
`Pass`、`Path`、`Prelude`、`SExpr` である。
これらを `Malgo.Core` 配下へ移すか、既存の名前空間を維持するかは、
依存方向を確認して個別に決定する。

次の分類は継承せず、移動の検証基準として明示的に扱う。

- `Elaborate.lean` は構文変換であるため `Malgo/Elaborate/` よりも、
  `Malgo/Frontend/Elaborate.lean` のような統一階層へ置く案を検討する。
- `Driver.lean` と `Cli.lean` はライブラリ API と entry point の境界を明確にする。
- `Data/` は汎用ユーティリティではなく、公開面の小さい補助モジュールとして維持する。

### Query を責務ごとのモジュールへ分割する

`Malgo/Query.lean` の役務を次のモジュールへ分ける。

- `Malgo/Query/Database.lean`: cache と source registry
- `Malgo/Query/Interface.lean`: interface の構築と変換
- `Malgo/Query/Engine.lean`: memoized fetch、dependency linking、invalidation
- `Malgo/Query.lean`: 後方互換のための集約 import

この分割により、`QueryDB`、interface projection、engine が依存方向に沿って分離される。
既存の利用箇所は互換性を保つために、移行期間中は re-export または
完全限定名の段階的更新で対応する。

### `Malgo.lean` を層ごとに分類する

ライブラリルートは、import の羅列ではなく役割の境界を示すグループへ整理する。

```text
基盤
フロントエンド
型推論と分析
Sequent IR
Query
Backend
Lint・Debug
Driver
```

`Malgo.Cli` はライブラリルートへ import しない。
実行ファイルの `Main.lean` は薄い entry point を維持する。

### namespace とファイルパスの対応を維持する

モジュール名とファイルパスの対応は変更しない。
新しいディレクトリを作る場合は、同名の namespace を作る。
ファイル名だけが移動して namespace が残る構成、namespaceだけが移動して
ファイル名が残る構成は採用しない。

### 挿入位置と互換性を固定する

モジュール移動だけで公開名を変更しない。
移動後も旧完全限定名を必要な移行期間だけ提供し、参照の置換後に削除する。
単一の機能を複数の名前空間へ重複定義しない。

## Implementation Plan

### Task 1: Query 配下の責務を分離する

- **Goal**: query database、interface、engine を読みやすいモジュール境界へ分ける。
- **Scope**: `Malgo/Query.lean`、新しい `Malgo/Query/Database.lean`、
  新しい `Malgo/Query/Interface.lean`、`Malgo/Query/Engine.lean`、
  query の呼び出し元。
- **Dependencies**: none
- **Steps**:
  1. `QueryDB` と cache factory を `Malgo.Query.Database`へ移す。
  2. `buildInterface` を `Malgo.Query.Interface`へ移す。
  3. `Malgo/Query.lean` を互換用の集約 import とする。
  4. Engine が database と interface の新しい名前空間を明示的に import する。
  5. 重複する `Driver.lean` の `buildInterface` を共通実装へ置き換える。
- **Verification**:
  `mise run build` と `mise run test` を実行し、query cache、interface、
  依存リンク、golden 出力に差分がないことを確認する。

### Task 2: 基盤モジュールを分類する

- **Goal**: `Malgo/` 直下の基盤モジュールへ役割別のディレクトリを与える。
- **Scope**: `Malgo/{Doc,Features,Id,Interface,Module,Monad,Pass,Path,Prelude,SExpr}.lean`
- **Dependencies**: Task 1
- **Steps**:
  1. dependency graph を確認し、循環 import を作らない移動順序を決める。
  2. 基盤型とユーティリティを `Malgo/Core/`へ移すか、既存の名前空間を維持するかを確定する。
  3. 移動対象ごとに namespace とファイルパスを同時に更新する。
  4. 利用箇所とライブラリルートの import を更新する。
  5. 移行期間中の旧完全限定名を互換 alias として公開する。
- **Verification**:
  `lake build` 相当のビルド、全テスト、import の循環検査を実行する。

### Task 3: フロントエンドとツール層を整理する

- **Goal**: source から pipeline への方向と、開発ツールの方向を読み取れる階層へする。
- **Scope**: `Syntax`、`Parser`、`Rename`、`Elaborate`、`Infer`、
  `Driver`、`Cli`、`Debug`、`Lint`
- **Dependencies**: Task 2
- **Steps**:
  1. `Elaborate` をフロントエンド階層へ配置するか、独立モジュールとして維持するかを確定する。
  2. `Cli` をライブラリの集約 import から除外する。
  3. `Debug` と `Lint` の責務を名前空間ごとに分ける。
  4. `Malgo.lean` を基盤、フロントエンド、分析、IR、query、backend、
     tooling のグループへ並べ替える。
- **Verification**:
  CLI gate、`mise run build`、`mise run test`、lint sources を実行する。

### Task 4: ドキュメントと移行ガイドを更新する

- **Goal**: 現在の階層だけを記述し、移行経緯を本文へ残さない。
- **Scope**: `README.md`、`AGENTS.md`、`CONTEXT.md` が存在する場合、
  新しいモジュール階層を示すコード配置図。
- **Dependencies**: Tasks 1–3
- **Steps**:
  1. README のソース構成へ主要な階層を記載する。
  2. AGENTS.md の project structure を実際のディレクトリへ合わせる。
  3. 削除されたパスと旧 namespace を案内しない。
- **Verification**:
  README、AGENTS.md、実際のファイルパスを照合し、リンク切れがないことを確認する。

## Verification

全タスク完了後は、次を実行する。

1. `mise run build`
2. `mise run test`
3. `scripts/cli-gate.sh`
4. `scripts/lint-sources.sh examples/malgo test/testcases runtime/malgo`
5. 名前空間とファイルパスの対応を機械的に検査するスクリプトまたはテスト
6. 旧モジュール名への不要な参照が移行期間中の互換 alias に限定されることを確認する

挙動差分は、golden 出力、diagnostic、CLI 終了コード、backend 出力、
IR fingerprint を基準に確認する。

## Risks

| Risk | Mitigation |
|------|------------|
| モジュール移動で import cycle が発生する | 秘密なタスクごとに dependency graph を確認し、基盤から上位へ移動する |
| 完全限定名の変更で外部利用とテストが壊れる | 移行期間中は旧 namespace を互換 alias として残し、参照置換後に削除する |
| 一括変更で IR 出力や診断パスが変わる | 持ち替え前後で golden と CLI gate を比較し、差分はモジュール名だけに限定する |
| 分類が実装構造ではなく見た目だけになる | 構造が表す依存方向と責務ごとに分割し、ファイルの移動だけでは完了としない |
| 巨大モジュールを無関係なファイルへ分割しすぎる | Query の責務分割を優先し、証明に依存する関係は同一モジュール内に保持する |
