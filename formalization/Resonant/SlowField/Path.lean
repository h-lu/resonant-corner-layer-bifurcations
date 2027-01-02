module
public import Resonant.SlowField.Remainder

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

def embed (t : ℝ) : ShapeBox.Hub := (0,(0,t),0)

lemma pull (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower) (i j : Axis)
    (R : Regime ι) (z a : ι → ℝ) (n : ℕ) :
    Mixed.Path R (fun _ => 0) false n (fun p t => field B S i j ρ (R.h p) (z p) (t+a p)) := by
  have hd : ∀ᶠ _ in R.l, ρ ∈ interior B.K := Eventually.of_forall fun _ => hr
  have hh := ShapeBox.fields (R := R) (d := fun _ => ρ) hd hs i j (fun p => (z p,a p)) n
  have he : ContDiff ℝ ∞ embed := by unfold embed; fun_prop
  apply (ShapeRead.pre_path (u := embed) he.contDiffAt rfl hh).congr
  filter_upwards with p
  filter_upwards with t
  simp [OperatorJets.shifted,embed,ShapeBox.shift,field,Prod.mk_add_mk]

lemma field_path (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower) (i j : Axis)
    (R : Regime ι) (z a : ι → ℝ) (n : ℕ) :
    Mixed.Path R a false n (fun p => field B S i j ρ (R.h p) (z p)) := by
  have hh := pull hr hs i j R z a n
  refine Run.of_iterated ?_ ?_
  · filter_upwards [R.down.eventually (Strip.valid (B.torus (interior_subset hr)).1)] with p hp
    exact ((hp.corrected S i j).smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  intro k hk
  apply Cost.of_le (hh.iterated k hk)
  filter_upwards with p
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_comp_add_const,
    zero_add,le_refl]

lemma approx_path (hA : ∀ l, ShapePeel.Symbolic (interior B.K) (A l))
    (hr : ρ ∈ interior B.K) (i j : Axis) (R : Regime ι) (z : ι → ℝ)
    (a : ℕ × ι → ℝ) (n : ℕ) :
    Mixed.Path (orders R) a false n
      (fun p => approx B i j A p.1 ρ (R.h p.2) (z p.2)) := by
  apply Run.of_iterated (Eventually.of_forall fun _ => (approx_reg hA hr _ _ _ _ _).contDiffAt)
  intro k _
  apply Cost.of_le (Cost.const _ (1:ℝ))
  apply eventually_orders.mpr
  filter_upwards with l
  filter_upwards [R.down.eventually (approx_bound hA hr i j k l),R.scale,
    R.down.eventually SlowEnergy.small] with p ht hh hs
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,Real.norm_of_nonneg zero_le_one]
  apply (ht _ _).trans
  have hp := pow_le_one₀ hs.1.le hs.2.1 (n := 9)
  linarith only [hp,mul_le_of_le_one_left (pow_nonneg hs.1.le 9) (scale_bound hh i j).2]

end Corner.SlowField
