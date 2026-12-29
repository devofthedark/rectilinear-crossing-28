#!/usr/bin/env bash
# Compare every file in H28/ and LeapsInBounds/ with the original, at a fixed commit of its repository.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
fetch() { # URL, commit, folder
  git init -q "$work/$3"
  git -C "$work/$3" fetch -q --depth 1 "$1" "$2"
  git -C "$work/$3" checkout -q FETCH_HEAD
}
fetch https://github.com/jiangshengdev/halving-lines-28 3e0b0de8a3a25aa46e10a19269284bda43de5514 h28
fetch https://github.com/daniel-munro/leaps-in-bounds ef7439afce8cf73d070e6bfe2a234f56e1e12de5 lib
count=0
while IFS= read -r file; do
  case $file in
    H28/*) original=$work/h28/lean/$file ;;
    *) original=$work/lib/formal/$file ;;
  esac
  cmp "$file" "$original"
  count=$((count + 1))
done < <(find H28 LeapsInBounds -type f)
echo "PASS  $count copied files are identical to the originals."
