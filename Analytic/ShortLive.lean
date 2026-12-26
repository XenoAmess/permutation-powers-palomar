module
public import StrongTheta
public import ShortPrimes
@[expose] public section
namespace ShortLive

theorem stock : ShortPrimes.Supply := by
  exact ShortPrimes.supply PrimeError.bound
end ShortLive
