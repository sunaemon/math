# Isolated Linux build & viewer sandbox for `tools/remote_sandbox.sh`.
# Provides only minimal OS build/archive prerequisites so `./setup.sh --run`
# provisions mise, GHC, Cabal, Lean, and TeX Live as an unprivileged user
# without sudo or host filesystem access.
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive \
    LANG=C.UTF-8 \
    LC_ALL=C.UTF-8

RUN apt-get update && apt-get install -y --no-install-recommends \
      build-essential \
      bzip2 \
      ca-certificates \
      curl \
      fontconfig \
      git \
      libgmp-dev \
      libncurses-dev \
      libnuma-dev \
      patch \
      perl \
      pkg-config \
      rsync \
      tzdata \
      unzip \
      xz-utils \
      zlib1g-dev \
      zstd \
    && rm -rf /var/lib/apt/lists/*
