module
public import Resonant.Minimum.Scale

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

def vector (B : Base N) (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  vecD B (Ξ i r).toRealChart

def mass (B : Base N) (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  massD B (Ξ i r).toRealChart

def inverse (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) :=
  opD B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart (p.H i)

def param (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) (i : ℕ) (r : Controls) :=
  parD B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart (p.H i) (p.H i ^ κ)

def height (B : Base N) (p : Pulses N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) (i : ℕ) (r : Controls) := spanD B (Ξ i r).toRealChart (p.H i ^ κ)

def block (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) (i : ℕ) (r : Controls) (t : ℝ) :=
  let z := param B p A₀ Ξ κ i r t
  (z.1.2,z.2)

def objective (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) (i : ℕ) (r : Controls) :=
  ScalarModel.minimum (param B p A₀ Ξ κ i r) (height B p Ξ κ i r)

variable (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H)
include ch hh

lemma vector_track : Track hh (vector B Ξ) := Track.tame (ch.paths hh).vector

lemma mass_track : Track hh (mass B Ξ) := Track.tame (ch.paths hh).moment

lemma inverse_track : Track hh (inverse B p A₀ Ξ) := Track.tame (ch.paths hh).right

lemma eigen_track : Track hh (fun i r => (Ξ i r).b) := Track.tame (ch.paths hh).eigen

lemma inv_mass_track : Track hh (fun i r t => (mass B Ξ i r t)⁻¹) :=
  Track.tame (ch.paths hh).inv_mass

lemma height_track (κ : ℝ) : Track hh (height B p Ξ κ) := Track.tame ((ch.paths hh).span κ)

lemma inv_height_track (κ : ℝ) : Track hh (fun i r t => (height B p Ξ κ i r t)⁻¹) :=
  Track.tame ((ch.paths hh).inv_span κ)

lemma core_track (κ : ℝ) :
    Track hh (fun i r t => (param B p A₀ Ξ κ i r t).1.1) :=
  Track.tame ((ch.paths hh).core κ)

lemma block_track (κ : ℝ) : Track hh (block B p A₀ Ξ κ) := by
  have h₁ : Track hh (fun i r t => (param B p A₀ Ξ κ i r t).1.2) :=
    Track.tame ((ch.paths hh).noise κ)
  have h₂ : Track hh (fun i r t => (param B p A₀ Ξ κ i r t).2) := by
    simp only [param,parD,ScalarModel.scaled,div_eq_mul_inv]
    exact (eigen_track ch hh).mul (inv_height_track ch hh κ)
  exact h₁.prod h₂

lemma param_track (κ : ℝ) : Track hh (param B p A₀ Ξ κ) :=
  Track.tame ((ch.paths hh).params κ)


end Corner.Minimum
