FROM mcr.microsoft.com/devcontainers/base:debian

RUN apt-get update && apt-get install -y build-essential curl libffi-dev libffi8ubuntu1 libncurses-dev libncurses6 libtinfo6 libgc-dev lsb-release wget gnupg pkg-config ripgrep retry && rm -rf /var/lib/apt/lists/*

RUN rm -rf /var/lib/apt/lists/*

USER vscode


# install mise
RUN curl https://mise.run | sh

RUN echo 'eval "$(/home/vscode/.local/bin/mise activate bash)"' >> /home/vscode/.bashrc