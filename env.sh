# Source this before any Lean/Lake/Python work in this project:  source ./env.sh
_DTW_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]:-${(%):-%x}}")" && pwd)"
export ELAN_HOME="$_DTW_ROOT/.elan"
export PATH="$ELAN_HOME/bin:$PATH"
# Shared-machine budget for P1: 3 threads, ~6 GB RAM
export OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=3 MKL_NUM_THREADS=3 VECLIB_MAXIMUM_THREADS=3 NUMEXPR_NUM_THREADS=3
export LEAN_NUM_THREADS=3
# Project-local TeX engine for paper/: binary and package cache stay in this folder
export PATH="$_DTW_ROOT/.tools:$PATH"
export TECTONIC_CACHE_DIR="$_DTW_ROOT/.tools/tectonic-cache"
