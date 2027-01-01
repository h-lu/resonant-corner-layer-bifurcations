module
public import Resonant.Control.Bound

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

def Rate (H : ℕ → ℝ) (f : ℕ → Controls → X) (a : ℝ) :=
  ∃ C > 0, ∀ᶠ i in atTop, Bound (f i) (C*(H i)^a)

def Poly (H : ℕ → ℝ) (f : ℕ → Controls → X) := ∃ a, Rate H f a

namespace Rate

lemma of_le {b : ℕ → ℝ} (h : ∀ᶠ i in atTop, Bound (f i) (b i)) (hc : 0 < C)
    (he : ∀ᶠ i in atTop, b i ≤ C * (H i)^a) : Rate H f a :=
  ⟨C,hc,(h.and he).mono fun _ hi => hi.1.mono hi.2⟩

lemma const {x : ℕ → X} (hc : 0 < C) (he : ∀ᶠ i in atTop, ‖x i‖ ≤ C*(H i)^a) :
    Rate H (fun i _ => x i) a := ⟨C,hc,he.mono fun _ hi => Bound.const hi⟩

lemma fixed (H : ℕ → ℝ) (x : X) : Rate H (fun _ _ => x) 0 :=
  const (show 0 < ‖x‖+1 by positivity) (Eventually.of_forall (fun _ => by simp))

lemma lower (hf : Rate H f a) (hh : Down H) (he : b ≤ a) : Rate H f b := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi ht
  exact hi.mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (hh.1 i) (le_of_lt ht) he) hC.le)

lemma small (hf : Rate H f a) (hh : Down H) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ i in atTop, Bound (f i) b := by
  obtain ⟨C,_,h⟩ := hf
  have ht : Tendsto (fun i => C * (H i)^a) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using (hh.2.2.rpow_const (Or.inr ha.le)).const_mul C
  exact (h.and (ht.eventually (gt_mem_nhds hb))).mono fun _ hi => hi.1.mono (le_of_lt hi.2)

lemma congr (hf : Rate H f a)
    (he : ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ), g i (move r u t) = f i (move r u t)) :
    Rate H g a := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,(h.and he).mono fun _ hi => hi.1.congr hi.2⟩

lemma add (hf : Rate H f a) (hg : Rate H g a) : Rate H (fun i r => f i r + g i r) a := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,k] with i hi hk
  rw [add_mul]
  exact hi.add hk

lemma sub (hf : Rate H f a) (hg : Rate H g a) : Rate H (fun i r => f i r - g i r) a := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,k] with i hi hk
  rw [add_mul]
  exact hi.sub hk

lemma map (hf : Rate H f a) (L : X →L[ℝ] Y) :
    Rate H (fun i r => L (f i r)) a := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨(‖L‖+1)*C,by positivity,?_⟩
  filter_upwards [h] with i hi
  rw [mul_assoc]
  exact (hi.map L).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hi.nonneg)

lemma app (ht : Rate H T a) (hf : Rate H f b) (hh : Down H) :
    Rate H (fun i r => T i r (f i r)) (a+b) := by
  obtain ⟨C,hC,h⟩ := ht
  obtain ⟨D,hD,k⟩ := hf
  refine ⟨2*C*D,by positivity,?_⟩
  filter_upwards [h,k] with i hi hk
  exact (hi.app hk).mono (le_of_eq (by rw [Real.rpow_add (hh.1 i)]; ring))

lemma bilin (hf : Rate H f a) (hu : Rate H u b) (hh : Down H) (L : X →L[ℝ] Y →L[ℝ] Z) :
    Rate H (fun i r => L (f i r) (u i r)) (a+b) := (hf.map L).app hu hh

lemma smul {g : ℕ → Controls → ℝ} (hf : Rate H f a) (hg : Rate H g b) (hh : Down H) :
    Rate H (fun i r => g i r • f i r) (b+a) := hg.bilin hf hh (ContinuousLinearMap.lsmul ℝ ℝ)

lemma mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → Controls → A}
    (hf : Rate H f a) (hg : Rate H g b) (hh : Down H) :
    Rate H (fun i r => f i r * g i r) (a+b) := hf.bilin hg hh (ContinuousLinearMap.mul ℝ A)

end Rate


end Corner.Control
