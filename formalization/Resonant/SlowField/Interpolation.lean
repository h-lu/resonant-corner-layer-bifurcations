module
public import Resonant.SlowField.Path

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

lemma flat (H : ShapePeel.Expansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (R : Regime ι) (z x : ι → ℝ) (k : ℕ) :
    Cost (orders R) true (fun p => iteratedDeriv k
      (error B S i j (Z i j) p.1 ρ (R.h p.2) (z p.2)) (x p.2)) := by
  let F := fun p : ℕ × ι => error B S i j (Z i j) p.1 ρ (R.h p.2) (z p.2)
  have hc : JetPull.Controlled (orders R) (fun p => x p.2) F := by
    intro w _ n
    exact (field_path hr hs i j (orders R) (fun p => z p.2) w n).sub
      (approx_path (H.reg i j) hr i j R z w n)
  have he := JetPull.upgrade hc (fun w _ => negligible H hr hs i j R z w) k
  apply Cost.of_le (he.iterated k le_rfl)
  exact Eventually.of_forall fun p => (norm_iteratedFDeriv_eq_norm_iteratedDeriv ..).symm.le

lemma remainder_bound (H : ShapePeel.Expansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (R : Regime ι) (z x : ι → ℝ) (k : ℕ) :
    ∃ n, ∀ᶠ p in R.l, |iteratedDeriv k (error B S i j (Z i j) n ρ (R.h p) (z p)) (x p)| ≤
      scale (R.h p) i j * tenth (R.h p)^9 / 2 := by
  have ht := (flat H hr hs i j R z x k) 4
  obtain ⟨n,hn⟩ := (eventually_orders.mp ht).exists
  refine ⟨n,?_⟩
  filter_upwards [hn,R.scale,R.down.eventually SlowEnergy.small,
    R.zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with p he hh hp hv
  rw [Real.norm_eq_abs] at he
  apply he.trans
  change R.h p ^ (4:ℝ) ≤ _
  have hs' : R.h p ≤ tenth (R.h p)^9 := hp.2.2.1.symm.trans_le
    (pow_le_pow_of_le_one hp.1.le hp.2.1 (by decide))
  have hx := mul_le_mul (scale_bound hh i j).1 hs' hh.1.le (scale_pos hh.1 i j).le
  rw [show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast]
  linarith only [hx,mul_le_mul_of_nonneg_left hv (pow_nonneg hh.1.le 3)]

end Corner.SlowField
