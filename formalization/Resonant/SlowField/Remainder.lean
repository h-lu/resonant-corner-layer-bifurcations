module
public import Resonant.SlowField.Approx

@[expose] public noncomputable section
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (Block)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : Block v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

def field (B : Block v P) (S : Scale) (i j : Axis) (ρ h z x : ℝ) :=
  Strip.correction S (B.Y ρ) h i j (z,x)

def error (B : Block v P) (S : Scale) (i j : Axis) (A : ℕ → Profile) (n : ℕ)
    (ρ h z : ℝ) := field B S i j ρ h z - approx B i j A n ρ h z

lemma error_eq (hh : 0 < h) (B : Block v P) (S : Scale) (i j : Axis)
    (A : ℕ → Profile) (n : ℕ) (ρ z x : ℝ) :
    error B S i j A n ρ h z x =
      scale h i j * ShapePeel.discrepancy B S i j A n (ρ,h) (z,x) := by
  have he := scale_pos hh i j
  rw [error,Pi.sub_apply,approx,ShapePeel.discrepancy,mul_sub]
  congr 1
  exact (mul_div_cancel₀ _ he.ne').symm

lemma error_bound (H : ShapePeel.Expansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x, |error B S i j (Z i j) n ρ h z x| ≤ h^n := by
  obtain ⟨m,C,hC,hb⟩ := H.global_bound (singleton_subset_iff.mpr hr)
    isCompact_singleton hs i j n
  filter_upwards [hb,log_bound m hC one_pos,Ioc_mem_nhdsGT one_pos,SlowEnergy.small,
    Strip.valid (B.torus (interior_subset hr)).1] with h ht hl hh hp hd z x
  by_cases hz : InBand h (z,x)
  · rw [error_eq hh.1,abs_mul,abs_of_pos (scale_pos hh.1 ..)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (scale_bound hh i j).2).trans
    apply (ht _ (mem_singleton ρ) (z,x)).trans
    have he : h ≤ tenth h := hp.2.2.1.symm.trans_le (pow_le_of_le_one hp.1.le hp.2.1 (by decide))
    have h₁ := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C*(1+|z|)^m)).trans (hl z hz)
    have hh' := hh.1
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (pow_nonneg hh'.le n)).trans_eq (mul_one _))
    dsimp only
    exact le_of_eq (by ring)
  have he : switch (B.Y ρ) h z = 0 := hd.off (le_of_not_ge hz)
  have hp' := hh.1
  rw [error,Pi.sub_apply,field,(hd.corrected S i j).off _ hz,approx,he,zero_mul,mul_zero,
    sub_zero,abs_zero]
  positivity

lemma negligible (H : ShapePeel.Expansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis)
    (R : Regime ι) (z : ι → ℝ) (a : ℕ × ι → ℝ) :
    Cost (orders R) true (fun p => error B S i j (Z i j) p.1 ρ (R.h p.2) (z p.2) (a p)) := by
  apply Cost.of_le (WaveBounds.powers R)
  apply eventually_orders.mpr
  filter_upwards with n
  filter_upwards [R.down.eventually (error_bound H hr hs i j n)] with p hp
  rw [Real.norm_eq_abs]
  exact (hp _ _).trans (Real.le_norm_self _)

end Corner.SlowField
