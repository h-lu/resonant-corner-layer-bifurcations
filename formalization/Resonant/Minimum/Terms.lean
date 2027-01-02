module
public import Resonant.Minimum.Block

@[expose] public noncomputable section
namespace Corner.Minimum
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope

def direct (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) (t : ℝ) :=
  mass B Ξ i r t * pair B (vector B Ξ i r t) (force B p A₀ i r t)

def image (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) (t : ℝ) :=
  inverse B p A₀ Ξ i r t (force B p A₀ i r t)

def projection (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) (t : ℝ) :=
  pair B (vector B Ξ i r t * vector B Ξ i r t) (image B p A₀ Ξ i r t)

def quadratic (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) (t : ℝ) :=
  mass B Ξ i r t * pair B (vector B Ξ i r t) ((image B p A₀ Ξ i r t)^2) -
    (projection B p A₀ Ξ i r t)^2

def terms (ν : ℝ) (b g y c : Line) (t : ℝ) :=
  ν*(g t + b t * y t) + ν^2*c t - (b t)^2/4

lemma tracks (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T₀ pwr) (he : Track hh (force B p A₀)) :
    Track hh (direct B p A₀ Ξ) ∧ Track hh (projection B p A₀ Ξ) ∧
      Track hh (quadratic B p A₀ Ξ) := by
  have hv := vector_track ch hh
  have hm := mass_track ch hh
  have hy : Track hh (image B p A₀ Ξ) := (inverse_track ch hh).app he
  have hz : Track hh (projection B p A₀ Ξ) := (hv.mul hv).bilin hy (pair B)
  refine ⟨hm.mul (hv.bilin he (pair B)),hz,?_⟩
  unfold quadratic
  simp only [sq]
  exact (hm.mul (hv.bilin (hy.mul hy) (pair B))).sub (hz.mul hz)

lemma algebra (x e : X B) (T : X B →L[ℝ] X B) (b m ν : ℝ) (hn : ν ≠ 0) :
    let y := T (ν⁻¹ • e)
    let w := pair B (x*x) y
    m * pair B x e + (m * pair B x ((T e)^2) - (b/2 - pair B x (x*T e))^2) =
      ν*(m*pair B x (ν⁻¹ • e) + b*w) + ν^2*(m*pair B x (y^2) - w^2) - b^2/4 := by
  simp only [map_smul,smul_eq_mul,smul_pow,pair_mul,mul_smul_comm]
  field_simp
  ring


end Corner.Minimum
