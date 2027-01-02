module
public import Resonant.Control.Paths

@[expose] public noncomputable section
namespace Corner.Complement
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Outside.Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}

def vectorAt (B : Base N) (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  vecD B (Ξ i r).toRealChart 0

def reducedAt (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) :=
  opD B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart (p.H i) 0

def Charts (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (γ T₀ pwr : ℝ) :=
  0 < pwr ∧ RealPaths B.d.Ω p.H p.L γ T₀ pwr (pulsePath p B.d A₀ Ξ)

namespace Charts
variable (s₀ : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H)
include s₀ hh

lemma paths : Paths B (indexed hh ControlLine) p.L γ T₀ pwr
    (Function.uncurry (pulsePath p B.d A₀ Ξ)) := indexed_paths hh s₀.1 s₀.2

lemma vector : Poly p.H (vectorAt B Ξ) :=
  Control.at_zero hh (F := fun i r => vecD B (Ξ i r).toRealChart) ((s₀.paths hh).vector 0)

lemma inverse : Poly p.H (reducedAt B p A₀ Ξ) :=
  Control.at_zero hh (F := fun i r => opD B (p.dataAt B.d r) (adjusted p B.d A₀ i r)
    (Ξ i r).toRealChart (p.H i)) ((s₀.paths hh).right 0)

lemma slices : ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
    let w := move r u t
    Slice B (p.dataAt B.d w) (adjusted p B.d A₀ i w) (Ξ i w).toRealChart (p.H i) p.L T₀ 0 := by
  filter_upwards [indexed_iff.mp (s₀.paths hh).slices] with i hi r u hr hu
  let j : ControlLine := (⟨r,hr⟩,⟨u,hu⟩)
  filter_upwards [hi j] with t ht
  exact ht 0 (abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg (hh.1 i).le _))

end Charts


end Corner.Complement
