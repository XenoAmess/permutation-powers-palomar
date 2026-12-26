module
public import Assembled
public import FullCoverH1
public import FullCoverH2
public import FullCoverH3
public import FullCoverH4
@[expose] public section
namespace FullCoverage
open Real Gain PrimeInputs Iterated Primorial Inputs Filter Topology

theorem verified : FullCover := by
  exact OMA.R_Erdos687_erdos_687_variants_fgkmt_R2.main
    OMA.coverH1 OMA.coverH2 OMA.coverH3 OMA.coverH4

theorem covered : Covered := by
  obtain ⟨b, hb, h⟩ := verified
  refine ⟨b, hb, h.mono ?_⟩
  rintro u ⟨k, hk, a, ha⟩
  refine ⟨k, hk, a, ?_⟩
  intro i hi hi'
  obtain ⟨p, hp, hp', hmod⟩ := ha i (Finset.mem_Icc.mpr ⟨hi, hi'⟩)
  exact ⟨p, Nat.mem_primesLE.mpr ⟨hp,hp'⟩, hmod⟩

theorem reduction (law : OrderLaw) (loc : Gain.Local) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/Landau.g m := by
  exact Assembled.corollary_reduction law loc covered
end FullCoverage
