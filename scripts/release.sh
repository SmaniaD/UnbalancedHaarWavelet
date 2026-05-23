#!/usr/bin/env bash
set -euo pipefail

if [ $# -ne 1 ]; then
  echo "Usage: $0 v0.1.0"
  exit 1
fi

TAG="$1"

# Basic checks
command -v git >/dev/null || { echo "Error: git was not found"; exit 1; }
command -v gh >/dev/null || { echo "Error: GitHub CLI 'gh' was not found"; exit 1; }
command -v lake >/dev/null || { echo "Error: lake was not found"; exit 1; }

if [ ! -f lakefile.toml ] && [ ! -f lakefile.lean ]; then
  echo "Error: run this script from the root of a Lake project."
  exit 1
fi

if [ -n "$(git status --porcelain)" ]; then
  echo "Error: there are uncommitted changes."
  echo "Commit them before creating the release."
  git status --short
  exit 1
fi

if git rev-parse "$TAG" >/dev/null 2>&1; then
  echo "Error: tag $TAG already exists locally."
  exit 1
fi

if git ls-remote --tags origin "$TAG" | grep -q "$TAG"; then
  echo "Error: tag $TAG already exists on GitHub."
  exit 1
fi

echo "==> Downloading the Mathlib cache, if available..."
lake exe cache get || true

echo "==> Building project..."
lake build

echo "==> Creating tag $TAG..."
git tag -a "$TAG" -m "Release $TAG"

echo "==> Pushing the current branch and tag to GitHub..."
CURRENT_BRANCH="$(git branch --show-current)"
git push origin "$CURRENT_BRANCH"
git push origin "$TAG"

echo "==> Creating GitHub release..."
gh release create "$TAG" \
  --title "$TAG" \
  --notes "Release $TAG with precompiled Lake build artifacts."

echo "==> Uploading precompiled artifacts with lake upload..."
lake upload "$TAG"

echo "==> Done."
echo "Release created: $TAG"
