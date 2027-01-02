module
public import Corner.Cluster
public import Corner.Tools

/-! Classical and weak meanings of the line and physical spectra. The
representatives below are identified almost everywhere in the form domains.
The Neumann equation is tested against all H¹ functions. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

structure LineJet where
  val : Line
  slope : Line

def LineDomain (f : LineJet) :=
  MemLp f.val 2 volume ∧ MemLp f.slope 2 volume ∧
  Integrable (fun s => |s| * (f.val s)^2) ∧
  ∀ w : Line, ContDiff ℝ ∞ w → HasCompactSupport w →
    (∫ s, f.val s * deriv w s + f.slope s * w s) = 0

def LineJet.same (f g : LineJet) :=
  f.val =ᵐ[volume] g.val ∧ f.slope =ᵐ[volume] g.slope

def lineJet (f : Line) : LineJet := ⟨f, deriv f⟩

def lineForm (V : Line) (f g : LineJet) :=
  ∫ s, f.slope s * g.slope s + 2*V s*f.val s*g.val s

def WeakLineMode (V : Line) (l : ℝ) (f : LineJet) :=
  LineDomain f ∧ (∫ s, (f.val s)^2) = 1 ∧
    ∀ w, LineDomain w → lineForm V w f = l * ∫ s, w.val s * f.val s

/-- Complete orthonormal list for the confining operator, with multiplicities.
The weak and classical unit vectors correspond in both directions. -/
def LineSpectrum (V : Line) :=
  (∀ l w, LineMode V l w → WeakLineMode V l (lineJet w)) ∧
  (∀ l f, WeakLineMode V l f → ∃ w, LineMode V l w ∧ f.same (lineJet w)) ∧
  ∃ l : ℕ → ℝ, ∃ w : ℕ → Line, Monotone l ∧ Tendsto l atTop atTop ∧
    (∀ i, LineMode V (l i) (w i)) ∧ (∀ i j, i ≠ j → (∫ s, w i s * w j s) = 0) ∧
    ∀ f : Line, MemLp f 2 volume → ∀ ε > (0 : ℝ), ∃ n : ℕ, ∃ a : Fin n → ℝ,
      (∫ s, (f s - ∑ i, a i*w i.val s)^2) < ε^2

structure PhysicalJet (N : ℕ) where
  val : Field N
  grad : E N → E N

def fieldJet (u : Field N) : PhysicalJet N := ⟨u, gradient u⟩

def PhysicalJet.same (d : Data N) (u w : PhysicalJet N) :=
  u.val =ᵐ[volume.restrict d.Ω] w.val ∧ u.grad =ᵐ[volume.restrict d.Ω] w.grad

def SobolevOne (d : Data N) (u : PhysicalJet N) :=
  MemLp u.val 2 (volume.restrict d.Ω) ∧ MemLp u.grad 2 (volume.restrict d.Ω) ∧
  ∀ φ : Field N, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ d.Ω →
    ∀ i : Fin N, (∫ x in d.Ω, u.val x * gradient φ x i + u.grad x i * φ x) = 0

def CompactEmbedding (d : Data N) :=
  ∀ u : ℕ → PhysicalJet N, (∀ i, SobolevOne d (u i) ∧
    (∫ x in d.Ω, ((u i).val x)^2 + ‖(u i).grad x‖^2) ≤ 1) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w : Field N, MemLp w 2 (volume.restrict d.Ω) ∧
      Tendsto (fun i => norm₂ d ((u (σ i)).val - w)) atTop (𝓝 0)

/-- In the weighted measure c_h b⁻² dx the multiplier b² cancels in
the form. Taking both weights equal to one recovers the divided operator P. -/
def neumannForm (d : Data N) (U : Family N) (c : Line) (h : ℝ) (u w : PhysicalJet N) :=
  c h * ∫ x in d.Ω, h^2 * inner ℝ (u.grad x) (w.grad x) + Z d U h x * u.val x * w.val x

def WeakMode (d : Data N) (U : Family N) (b : Field N) (c : Line) (h l : ℝ)
    (u : PhysicalJet N) :=
  SobolevOne d u ∧ weighted d b c h u.val u.val = 1 ∧
    ∀ w, SobolevOne d w → neumannForm d U c h w u = l * weighted d b c h w.val u.val

def PhysicalSpectrum (d : Data N) (U : Family N) (b : Field N) (c : Line) (h : ℝ) :=
  (∀ l u, WMode d U b c h l u → WeakMode d U b c h l (fieldJet u)) ∧
  (∀ l u, WeakMode d U b c h l u →
    ∃ w, WMode d U b c h l w ∧ u.same d (fieldJet w)) ∧
  (∃ l : ℕ → ℝ, ∃ e : ℕ → Field N, Monotone l ∧ Tendsto l atTop atTop ∧
    (∀ i, WMode d U b c h (l i) (e i)) ∧
    (∀ i j, i ≠ j → weighted d b c h (e i) (e j) = 0) ∧
    ∀ f : Field N, MemLp f 2 (volume.restrict d.Ω) → ∀ ε > (0 : ℝ),
      ∃ n : ℕ, ∃ a : Fin n → ℝ,
        let w := f - ∑ i, a i • e i.val
        weighted d b c h w w < ε^2) ∧
  (∀ i : ℕ, 0 < i → ∃! l, Ordered d h (U h) i l) ∧
  (∀ l u, Mode d h (U h) l u ↔ WMode d U 1 1 h l u) ∧
  ∃ n z, Inertia d h (U h) n z ∧ WCount d U b c h (Iio 0) n ∧ WCount d U b c h {0} z

end Corner
