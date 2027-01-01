module
public import Resonant.Control.Limit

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

def Rapid (H : ℕ → ℝ) (f : ℕ → Controls → X) := ∀ a : ℝ, Rate H f a

lemma Rate.poly (hf : Rate H f a) : Poly H f := ⟨_,hf⟩
lemma Rapid.poly (hf : Rapid H f) : Poly H f := (hf 0).poly

lemma Poly.add (hf : Poly H f) (hg : Poly H g) (hh : Down H) :
    Poly H (fun i r => f i r + g i r) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  exact ((h.lower hh (min_le_left a b)).add (k.lower hh (min_le_right a b))).poly

lemma Poly.sub (hf : Poly H f) (hg : Poly H g) (hh : Down H) :
    Poly H (fun i r => f i r - g i r) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  exact ((h.lower hh (min_le_left a b)).sub (k.lower hh (min_le_right a b))).poly

lemma Poly.mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → Controls → A}
    (hf : Poly H f) (hg : Poly H g) (hh : Down H) :
    Poly H (fun i r => f i r * g i r) := hf.bilin hg hh (ContinuousLinearMap.mul ℝ A)

lemma Poly.map (hf : Poly H f) (L : X →L[ℝ] Y) : Poly H (fun i r => L (f i r)) := by
  obtain ⟨_,h⟩ := hf
  exact (h.map L).poly

lemma Poly.congr (hf : Poly H f)
    (he : ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ), g i (move r u t) = f i (move r u t)) :
    Poly H g := by
  obtain ⟨_,h⟩ := hf
  exact (h.congr he).poly

namespace Rapid

lemma vanish (hf : Rapid H f) (hh : Down H) : Vanishing f := (hf 1).vanish hh one_pos

lemma congr (hf : Rapid H f)
    (he : ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ), g i (move r u t) = f i (move r u t)) :
    Rapid H g := fun a => (hf a).congr he

lemma add (hf : Rapid H f) (hg : Rapid H g) : Rapid H (fun i r => f i r + g i r) :=
  fun a => (hf a).add (hg a)

lemma sub (hf : Rapid H f) (hg : Rapid H g) : Rapid H (fun i r => f i r - g i r) :=
  fun a => (hf a).sub (hg a)

lemma map (hf : Rapid H f) (L : X →L[ℝ] Y) : Rapid H (fun i r => L (f i r)) :=
  fun a => (hf a).map L

lemma app (hf : Rapid H f) (ht : Poly H T) (hh : Down H) :
    Rapid H (fun i r => T i r (f i r)) := by
  obtain ⟨a,h⟩ := ht
  intro b
  simpa only [add_sub_cancel] using h.app (hf (b-a)) hh

lemma bilin (hu : Rapid H u) (hf : Poly H f) (hh : Down H) (L : X →L[ℝ] Y →L[ℝ] Z) :
    Rapid H (fun i r => L (f i r) (u i r)) := hu.app (hf.map L) hh

lemma mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → Controls → A}
    (hg : Rapid H g) (hf : Poly H f) (hh : Down H) :
    Rapid H (fun i r => f i r * g i r) := hg.bilin hf hh (ContinuousLinearMap.mul ℝ A)

lemma smul {g : ℕ → Controls → ℝ} (hf : Rapid H f) (hg : Poly H g) (hh : Down H) :
    Rapid H (fun i r => g i r • f i r) := hf.bilin hg hh (ContinuousLinearMap.lsmul ℝ ℝ)

end Rapid


end Corner.Control
