module
public import Resonant.Carrier.Aligned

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


lemma add_left (hf : rapidWave f) (hg : rapidWave g) (hw : rapidWave w) :
    bracket (f+g) w = bracket f w + bracket g w := by
  rw [← bracket_conj hw (add_rapid hf hg),bracket_add hw hf hg,map_add,
    bracket_conj hw hf,bracket_conj hw hg]

lemma both (hf : rapidWave f) (hg : rapidWave g) (hu : rapidWave u) (hw : rapidWave w) :
    bracket (f+g) (u+w) = bracket f u + bracket g w + (bracket f w + bracket g u) := by
  rw [add_left hf hg (add_rapid hu hw),bracket_add hf hu hw,bracket_add hg hu hw]
  ring

lemma Response.diag (hr : Response v t p U) (hh : ∀ x, ‖a₀ x‖^2 = F x) :
    bracket (tensor (forcingLine v) a₀) (tensor U a₀) = (p:ℂ)*(avg F:ℂ) := by
  rw [separated,self hh,hr.value]

lemma Response.off (hr : Response v t p U) (ha : Tone b A a₀) (hb : Tone c A a₁)
    (hε : 0 ≤ ε) (hc : 1 ≤ ε*|c-b|) :
    ‖bracket (tensor (forcingLine v) a₀) (tensor U a₁)‖ ≤
      |p| * (4*A*A)*ε := by
  rw [separated,← hr.value,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (different ha hb hε hc) (abs_nonneg _)

def total (U V : Line) (a d : ℝ → ℂ) :=
  tensor U a + tensor V d + tensor V (star d)

def rhs (v : Normal) (a d : ℝ → ℂ) :=
  total (forcingLine v) (forcingLine v) a d

lemma terms (hF : Radial F) (hU : Radial U) (hV : Radial V)
    (ha : Circular a₀) (hd : Circular a₁) :
    let f := tensor F a₀
    let g := tensor F a₁
    let w := tensor F (star a₁)
    let u := tensor U a₀
    let y := tensor V a₁
    let z := tensor V (star a₁)
    bracket (total F F a₀ a₁) (total U V a₀ a₁) =
      (bracket f u + bracket g y + bracket w z) +
        ((bracket f y + bracket f z) + (bracket g u + bracket w u) + (bracket g z + bracket w y)) := by
  have hf := tensor_ok hF ha
  have hg := tensor_ok hF hd
  have hw := tensor_ok hF hd.conj
  have hu := tensor_ok hU ha
  have hy := tensor_ok hV hd
  have hz := tensor_ok hV hd.conj
  dsimp only [total]
  rw [both (add_rapid hf hg) hw (add_rapid hu hy) hz,both hf hg hu hy,add_left hf hg hz,
    bracket_add hw hu hy]
  ring


end Corner.Carrier
