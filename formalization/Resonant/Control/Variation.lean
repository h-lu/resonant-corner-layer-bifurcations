module
public import Resonant.Control.Paths

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}

/-- Bounds on a family along the whole closed control box. -/
def Size (H : ℕ → ℝ) (f : ℕ → Controls → X) (a : ℝ) :=
  ∃ C > 0, ∀ᶠ i in atTop, ∀ r, Box r → ‖f i r‖ ≤ C*(H i)^a

/-- All powers for one variation, with the value left unrestricted. -/
def FlatDeriv (H : ℕ → ℝ) (f : ℕ → Controls → X) :=
  ∀ K : ℝ, ∃ C > 0, ∀ᶠ i in atTop, ∀ r u, Box r → Box u →
    ∃ v, HasDerivAt (fun t => f i (move r u t)) v 0 ∧ ‖v‖ ≤ C*(H i)^K

lemma Rate.size (hf : Rate H f a) : Size H f a := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,h.mono fun _ hi x hx => (hi x hx).1⟩

lemma FlatDeriv.rate (hf : FlatDeriv H f) (hs : Size H f a) : Rate H f a := by
  obtain ⟨C,hC,h⟩ := hf a
  obtain ⟨D,hD,k⟩ := hs
  refine ⟨max C D,by positivity,?_⟩
  filter_upwards [h,k] with i hi hk r hr
  have hp : 0 ≤ H i ^ a := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (hk r hr)) hD
  refine ⟨(hk r hr).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp),fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := hi _ _ hr hu
  exact ⟨v,hv,hb.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp)⟩

lemma FlatDeriv.map (hf : FlatDeriv H f) (L : X →L[ℝ] Y) :
    FlatDeriv H (fun i r => L (f i r)) := by
  intro K
  obtain ⟨C,hC,h⟩ := hf K
  refine ⟨(‖L‖+1)*C,by positivity,?_⟩
  filter_upwards [h] with i hi r u hr hu
  obtain ⟨v,hv,hb⟩ := hi _ _ hr hu
  refine ⟨L v,L.hasFDerivAt.comp_hasDerivAt _ hv,(L.le_opNorm v).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right one_pos.le) hb (norm_nonneg _) (by positivity)

lemma FlatDeriv.mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → Controls → A}
    (hf : FlatDeriv H f) (hg : FlatDeriv H g) (hh : Down H) (hp : Poly H f) (hq : Poly H g) :
    FlatDeriv H (fun i r => f i r * g i r) := by
  intro K
  obtain ⟨a,ha,h₁,hp⟩ := hp
  obtain ⟨b,hb,h₂,hq⟩ := hq
  obtain ⟨c,hc,he⟩ := hf (K-b)
  obtain ⟨d,hd,hg⟩ := hg (K-a)
  refine ⟨c*hb+ha*d,by positivity,?_⟩
  filter_upwards [hp,hq,he,hg] with i hp hq hf hg r u hr hu
  obtain ⟨v,hv,hv'⟩ := hf _ _ hr hu
  obtain ⟨w,hw,hw'⟩ := hg _ _ hr hu
  have ht := hh.1 i
  refine ⟨_,hv.mul hw,(norm_add_le ..).trans ?_⟩
  simp only [FiniteMean.move_zero]
  refine (add_le_add ((norm_mul_le ..).trans (mul_le_mul hv' (hq r hr).1 (norm_nonneg _)
    (by positivity))) ((norm_mul_le ..).trans (mul_le_mul (hp r hr).1 hw' (norm_nonneg _)
    (by positivity)))).trans_eq ?_
  rw [mul_mul_mul_comm c,mul_mul_mul_comm ha,← Real.rpow_add ht,← Real.rpow_add ht,
    sub_add_cancel,add_sub_cancel,add_mul]


end Corner.Control
