module
public import Resonant.RankOne.Inputs

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

lemma tested_graph (hp : GraphPoint B U i H₀ (δ^4) F W t x)
    (hr : Regular B U i H₀ δ t) (hs : Tested B U i H₀ δ r t) (hx : |x| ≤ r) :
    ScalarGraph B.d U H₀ t x (realChart B U i H₀ δ F W) := by
  have he := Morse.Strip.direct hs x hx
  exact hp.scalarGraph (hr.coord hs hx)
    (he.derivative (Morse.Strip.horizontal hs) (Morse.Strip.vertical hs))
    (Morse.Strip.square hs hx) (Morse.Strip.recover hs hx)

lemma tested_minimum (hg : ∀ x : ℝ, |x| ≤ r → GraphPoint B U i H₀ (δ^4) F W t x)
    (hr : Regular B U i H₀ δ t) (hs : Tested B U i H₀ δ r t) (hm : 0 < mass B U i H₀ t) :
    Minimum B.d U H₀ t r (realChart B U i H₀ δ F W) := by
  have hi := Morse.Strip.interior hs
  have hv := (hg _ hi.le).vec
  have hm' : (realChart B U i H₀ δ F W).M₃ B.d t = mass B U i H₀ t := (pair_cube hv).symm
  unfold Minimum
  rw [hm']
  exact ⟨Morse.Strip.convex hs,fun x hx => tested_graph (hg x hx) hr hs hx,
    Morse.Strip.unique_min hs,fun _ hy => Morse.Strip.roots hs hm (fun _ => rfl) hy⟩

lemma to_power (hh : 0 < H₀) (K : ℝ) : H₀ ^ (4*K) = (H₀^K)^4 := by
  rw [mul_comm,← Real.rpow_mul_natCast hh.le K 4]
  norm_num

structure RealStrip (B : Base N) (U : Family N) (h : ℝ) (i : ℕ)
    (L A₀ c K T p : ℝ) (F : Family N) (W : ℝ × ℝ → Field N) : Prop where
  rect : Rectangle B U h i L A₀ c (4*K) T p F W
  reg : ∀ t : ℝ, |t| ≤ h^p → Regular B U i h (h^K) t
  tests : ∀ t : ℝ, |t| ≤ h^p → Tested B U i h (h^K) (h^T) t

namespace RealStrip
variable (hs : RealStrip B U H₀ i L A₀ c K T p₀ F W)
include hs

lemma graph (ht : |t| ≤ H₀^p₀) (hx : |x| ≤ H₀^T) :
    GraphPoint B U i H₀ ((H₀^K)^4) F W t x := by
  rw [← to_power hs.rect.spectrum.band.pos]
  exact hs.rect.graph _ ht _ hx

lemma minimum (ht : |t| ≤ H₀^p₀) :
    Minimum B.d U H₀ t (H₀^T) (realChart B U i H₀ (H₀^K) F W) :=
  tested_minimum (fun _ hh => hs.graph ht hh) (hs.reg _ ht) (hs.tests _ ht)
    (hs.rect.spectrum.band.frame _ ht).oriented.2

lemma continued (ht : |t| ≤ H₀^p₀) :
    ContinueMode B.d U H₀ t (realChart B U i H₀ (H₀^K) F W) :=
  (hs.rect.spectrum.band.continue_mode ht _ rfl rfl).1
end RealStrip

end Corner.RankOne
