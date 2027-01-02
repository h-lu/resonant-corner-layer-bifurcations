module
public import Resonant.ShapePeel.Multiply

@[expose] public noncomputable section
namespace Corner.ShapePeel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}

lemma step_pow (K : Set ℝ) (n : ℕ) : Size K n (step^n) := by
  refine ⟨0,1,one_pos,?_⟩
  filter_upwards [pos K] with y hy
  simp [step,abs_pow,abs_of_pos hy,GroundForm.height]

lemma descend (ha : ∀ i, Symbolic I (A i)) (d : ShapeSlide.Domain I K)
    (hne : n ≤ m) (hr : Size K n (R - sample A m)) : Size K n (R - sample A n) := by
  induction m, hne using Nat.le_induction with
  | base => exact hr
  | succ m hm ih =>
    apply ih
    have hu := ((step_pow K m).mul ((ha m).size d)).lower (by omega : n ≤ m + 0)
    rw [sample_more,← sub_sub] at hr
    simpa only [sub_add_cancel] using hr.add hu

def raw (B : Block v P) : ShapeOrder.Family := fun q p => pot (B.Y q.1) q.2 p

def coef (B : Block v P) (n : ℕ) : Profile :=
  fun p z => 2 * ShapeCut.rad P (B.profile n) p z

lemma coef_reg (B : Block v P) (n : ℕ) : Symbolic P.I (coef B n) :=
  ⟨_,(ShapeCut.growth B.family (B.profiles.data n)).scale_by B.family.1 _⟩

lemma raw_source (B : Block v P) : Source (interior B.K) (raw B) (coef B) := by
  have ha (n : ℕ) := (coef_reg B n).restrict (interior_subset.trans B.inside)
  refine ⟨ha,fun K d n => ?_⟩
  apply descend ha d (m := 2*(n+1)+1) (by omega)
  refine ⟨0,2,two_pos,?_⟩
  filter_upwards [inside K,(time K).eventually
    (ShapeTail.value B.choice B.profiles B.family B.inside n)] with y hy he
  have hz : |y.2.1| ≤ 8*Rlog y.1.2 :=
    le_trans hy.2 (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  specialize he _ (interior_subset (d.inside hy.1)) _ hz y.2.2
  rw [trunc_at,Finset.mul_sum] at he
  simp only [Pi.sub_apply,Pi.sub_apply,GroundForm.height,pow_zero,mul_one,sample,coef,
    ShapeCut.rad,mul_left_comm _ (2:ℝ)]
  exact he

lemma coef_center (B : Block v P) (hp : p ∈ Sector P.I) (z : ℝ) :
    (ShapeKinetic.width P p 0)^2 * coef B 0 p z = 2 * v.lower z := by
  rw [ShapeKinetic.width_zero,coef,mul_left_comm]
  exact congrArg (fun x : ℝ => 2*x) (ShapePotential.center B (q := (p.1,0)) hp.1 (z,p.2))

lemma coef_even (B : Block v P) (p : Plane) : Function.Even (coef B 0 p) := by
  intro z
  exact congrArg (fun x : ℝ => 2*x) (ShapePotential.even B (p.1,0) (z,p.2))

lemma coef_odd (hp : p ∈ Sector (interior B.K)) : Function.Odd (coef B 1 p) := by
  intro z
  change 2 * (B.Y p.1).first (-z) p.2 = -(2 * (B.Y p.1).first z p.2)
  rw [← mul_neg]
  exact congrArg (fun x : ℝ => 2*x) (ShapePotential.odd_first (interior_subset hp.1) p.2 z)

end Corner.ShapePeel
