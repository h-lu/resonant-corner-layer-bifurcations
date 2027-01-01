module
public import Resonant.Carrier.RealPart

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


lemma product_norm (hf : rapidWave f) (hg : rapidWave g) (hb : ∀ z x, ‖f z x‖ ≤ c) :
    waveNorm (f*g) ≤ c * waveNorm g := by
  apply monotone_norm (mul_rapid hf hg) hg
  intro z x
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)

def mult (M : Cylinder) (h : ℝ) (f : Wave) : Wave := fun z x => (multiplier M h z x:ℂ)*f z x
def base (M : Cylinder) (f : Wave) : Wave := fun z x => weight M x*f z x

lemma diff_eq (M : Cylinder) (h : ℝ) (f g : Wave) :
    sourceW M h f - squareSource M g =
      (mult M h f - base M g)*f + base M (f-g)*g := by
  funext z x
  simp only [mult,sourceW,squareSource,base,weight,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
  ring

lemma replacement (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hs : ∀ z x, |multiplier M h z x - Nzero M x| ≤ η)
    (hw : ∀ x, ‖weight M x‖ ≤ A) (hu : ∀ z x, ‖f z x‖ ≤ B)
    (hh : ∀ z x, ‖f z x - g z x‖ ≤ C) :
    waveNorm (sourceW M h f - squareSource M g) ≤
      (η*B+A*C)*waveNorm f + A*C*waveNorm g := by
  have h₁ : rapidWave (mult M h f - base M g) :=
    sub_rapid (hd.mult_rapid hf) (hd.nzero_mul hg)
  have h₂ : rapidWave (base M (f-g)) := hd.nzero_mul (sub_rapid hf hg)
  have ht (z x : ℝ) : ‖base M (f-g) z x‖ ≤ A*C := factors (hw x) (hh z x)
  rw [diff_eq]
  refine (wave_add (mul_rapid h₁ hf) (mul_rapid h₂ hg)).trans
    (add_le_add (product_norm h₁ hf ?_) (product_norm h₂ hg ht))
  intro z x
  have he : (mult M h f - base M g) z x =
      ((multiplier M h z x - Nzero M x:ℝ):ℂ)*f z x + base M (f-g) z x := by
    simp only [mult,base,weight,Pi.sub_apply,Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add (factors ?_ (hu z x)) (ht z x))
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hs z x


end Corner.Carrier
