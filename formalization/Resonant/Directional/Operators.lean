module
public import Resonant.Directional.Jets

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away RankOne
variable {ι X Y Z W : Type} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {R : Regime ι} {D : ι → Set X} {τ : X → ℝ} {n k : ℕ}
  {f g : ι → ℝ → X → ℝ → Y} {u : ι → ℝ → X → ℝ → Z}


namespace Jets

lemma nearby {y : ℝ} {F : ℝ → Y} (h : ContDiffAt ℝ ∞ F y) :
    ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ F t :=
  ((h.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono fun _ hi =>
    hi.differentiableAt one_ne_zero

lemma prod (h : Jets R D τ n f) (hu : Jets R D τ n u) :
    Jets R D τ n (fun i a x t => (f i a x t,u i a x t)) := by
  induction n generalizing f u with
  | zero =>
    refine zero ?_ (h.base.prod hu.base)
    filter_upwards [h.reg,hu.reg] with i hi hj
    filter_upwards [hi,hj] with a ha hb x hx
    exact (ha _ hx).prodMk (hb _ hx)
  | succ n ih =>
    apply (ih h.down hu.down).build
    apply (ih h.next hu.next).congr
    filter_upwards [h.reg,hu.reg] with i hi hj
    filter_upwards [hi,hj] with a ha hb x hx
    filter_upwards [nearby (ha _ hx),nearby (hb _ hx)] with y hy ht
    exact (hy.hasDerivAt.prodMk ht.hasDerivAt).deriv

lemma clm (h : Jets R D τ n f) (L : Y →L[ℝ] Z) :
    Jets R D τ n (fun i a x t => L (f i a x t)) := by
  induction n generalizing f with
  | zero =>
    refine zero ?_ (h.base.clm L)
    filter_upwards [h.reg] with i hi
    filter_upwards [hi] with a ha x hx
    exact L.contDiff.contDiffAt.comp _ (ha _ hx)
  | succ n ih =>
    apply (ih h.down).build
    apply (ih h.next).congr
    filter_upwards [h.reg] with i hi
    filter_upwards [hi] with a ha x hx
    filter_upwards [nearby (ha _ hx)] with y hy
    exact (L.hasFDerivAt.comp_hasDerivAt _ hy.hasDerivAt).deriv

lemma add (h : Jets R D τ n f) (h' : Jets R D τ n g) :
    Jets R D τ n (fun i a x t => f i a x t + g i a x t) :=
  (h.prod h').clm (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

lemma sub (h : Jets R D τ n f) (h' : Jets R D τ n g) :
    Jets R D τ n (fun i a x t => f i a x t - g i a x t) :=
  (h.prod h').clm (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)

lemma neg (h : Jets R D τ n f) : Jets R D τ n (fun i a x t => - f i a x t) :=
  h.clm (-(ContinuousLinearMap.id ℝ Y))

lemma app {A : ι → ℝ → X → ℝ → Y →L[ℝ] Z} (h : Jets R D τ n A) (hf : Jets R D τ n f) :
    Jets R D τ n (fun i a x t => A i a x t (f i a x t)) := by
  induction n generalizing f A with
  | zero =>
    refine zero ?_ (h.base.app hf.base)
    filter_upwards [h.reg,hf.reg] with i hi hj
    filter_upwards [hi,hj] with a ha hb x hx
    exact (ha _ hx).clm_apply (hb _ hx)
  | succ n ih =>
    apply (ih h.down hf.down).build
    apply ((ih h.next hf.down).add (ih h.down hf.next)).congr
    filter_upwards [h.reg,hf.reg] with i hi hj
    filter_upwards [hi,hj] with a ha hb x hx
    filter_upwards [nearby (ha _ hx),nearby (hb _ hx)] with y hy ht
    exact (hy.hasDerivAt.clm_apply ht.hasDerivAt).deriv

lemma bilin (h : Jets R D τ n f) (hu : Jets R D τ n u) (L : Y →L[ℝ] Z →L[ℝ] W) :
    Jets R D τ n (fun i a x t => L (f i a x t) (u i a x t)) :=
  (h.clm L).app hu

lemma smul (h : Jets R D τ n f) {r : ι → ℝ → X → ℝ → ℝ} (hr : Jets R D τ n r) :
    Jets R D τ n (fun i a x t => r i a x t • f i a x t) :=
  hr.bilin h (ContinuousLinearMap.lsmul ℝ ℝ)

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {p q : ι → ℝ → X → ℝ → A}

lemma mul (h : Jets R D τ n p) (h' : Jets R D τ n q) :
    Jets R D τ n (fun i a x t => p i a x t * q i a x t) :=
  h.bilin h' (ContinuousLinearMap.mul ℝ A)

lemma pow (h : Jets R D τ n p) (k : ℕ) :
    Jets R D τ n (fun i a x t => (p i a x t)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const h.base.compact _ _ _
  | succ k ih => simp only [pow_succ]; exact ih.mul h

end Jets
end Corner.Directional
