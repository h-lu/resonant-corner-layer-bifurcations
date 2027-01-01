module
public import Corner.Normal

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Exact physical charts, universal sequence space and the spherical theorem. -/

abbrev Datum := Set.Icc (-1 : ℝ) 1
abbrev Code := ℕ → Datum × Datum
def center (z : Code) (i : ℕ) : ℝ := (z i).1.val
def kind (z : Code) (i : ℕ) : ℝ := (z i).2.val

/-- The topology on Code is the product of compact intervals, with no uniform
norm on the infinite sequence. Target continuity uses every smooth seminorm. -/
def Injection (d : Data N) (U : Set (Field N)) (p : Code → Field N) :=
  (∀ z, Smooth d.closed (p z) ∧ p z ∈ U) ∧
  (∀ z w, Same d (p z) (p w) → z = w) ∧
  (∀ z, ∀ l : ℕ, ∀ ε > 0, ∀ᶠ w in 𝓝 z, Close d l ε (p w) (p z)) ∧
  ∀ z w, JetEq d.surface (p z) (p w) ∧ JetEq d.surface (p z + d.q) (p w + d.q) ∧
    JetEq d.surface (p z - d.q) (p w - d.q)

def timeH (H t : ℝ) := H * Real.exp t
def win (H p : ℝ) := {h : ℝ | 0 < h ∧ |Real.log (h/H)| ≤ H^p}
def rad (c η δ t : ℝ) := (t-c*δ)^2 - η*δ^2
def root (c η δ t X : ℝ) := X^2 = rad c η δ t

/-- (1.5) uses common scales and a physical window, including both endpoints. -/
structure Windows where
  H : ℕ → ℝ
  δ : ℕ → ℝ
  power : ℝ
  M : ℕ
  B : ℝ

def Windows.valid (w : Windows) :=
  Down w.H ∧ StrictAnti w.H ∧ 0 < w.power ∧ 2 ≤ w.M ∧ 0 < w.B ∧
  (∀ j, 0 < w.δ j ∧ 2 * w.δ j < (w.H j)^w.power) ∧ SeqFlat w.H w.δ ∧
  Pairwise (fun i j => Disjoint (win (w.H i) w.power) (win (w.H j) w.power))

/-- A smooth inverse is concretely exhibited by a smooth scalar function of t
and an L² measurement of u with smooth test field. The other inverse coordinate
is log(h/H). Joint smoothness in x gives smoothness in every spatial norm. -/
def Embeds (d : Data N) (S : Set (ℝ × ℝ)) (u : ℝ → ℝ → Field N) :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ S ⊆ U ∧
  ∃ e : Family N, ∃ g : ℝ × ℝ → ℝ, ∀ z ∈ U,
    (∀ x ∈ d.closed,
      ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × E N => u a.1.1 a.1.2 a.2) (z,x) ∧
      ContDiffAt ℝ ∞ (fun a : ℝ × E N => e a.1 a.2) (z.1,x)) ∧
    (let b := Pairing d (e z.1) (u z.1 z.2)
     ContDiffAt ℝ ∞ g (z.1,b) ∧ g (z.1,b) = z.2) ∧
    (∀ Y, (z.1,Y) ∈ U → Same d (u z.1 z.2) (u z.1 Y) → Y = z.2)

/-- All solutions are identified on the closure, never by extension outside it. -/
def ExactSlice (d : Data N) (D : Set (E N)) (B : ℝ) (M : ℕ) (θ h : ℝ)
    (R : ℝ → Prop) (lift : ℝ → Field N) :=
  (∀ X, R X → Layer d D B M θ h (lift X)) ∧
  (∀ u, Layer d D B M θ h u → ∃! X, R X ∧ Same d u (lift X))

def SignedInertia (d : Data N) (h : ℝ) (u : Field N) (n : ℕ) (X : ℝ) :=
  Inertia d h u (n + if X < 0 then 1 else 0) (if X = 0 then 1 else 0)

/-- (7.24), including a smooth shift through intervals without real roots. -/
structure Chart (N : ℕ) where
  lift : ℝ → ℝ → Field N
  shift : Line
  coeff : Line

def Chart.level (χ : Chart N) (t X : ℝ) := χ.shift t + 2 * Real.sqrt (χ.coeff t) * X
def Chart.split (χ : Chart N) (c η δ t : ℝ) :=
  let r := Real.sqrt (rad c η δ t)
  χ.level t r - χ.level t (-r)

/-- Exact separated-branch minimum, unique even at superalgebraically small scales.
The final identity concerns the unscaled operator. -/
def Separation (χ : Chart N) (H r c η δ a : ℝ) :=
  let t₀ := c*δ
  let s := χ.split c η δ
  s t₀ = 4*a*δ*Real.sqrt (-η) ∧
    (∀ t : ℝ, |t| ≤ r → 0 < s t ∧ (t ≠ t₀ → s t₀ < s t)) ∧
    HasDerivAt s 0 t₀ ∧ HasDerivAt (fun t => timeH H t * s t) (timeH H t₀ * s t₀) t₀ ∧
    0 < timeH H t₀ * s t₀

def Crossing (d : Data N) (χ : Chart N) (t₀ : ℝ) :=
  (∃ x ∈ d.closed,
    deriv (fun t => χ.lift t (t-t₀) x) t₀ ≠ deriv (fun t => χ.lift t (t₀-t) x) t₀) ∧
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    HasDerivAt (fun t => χ.level t (σ*(t-t₀))) (σ*2*Real.sqrt (χ.coeff t₀)) t₀

/-- At the two folds, use μ itself as local parameter, preserving the orientation
and multiplying the curvature by the actual half-width, however small. -/
def Curvature (d : Data N) (χ : Chart N) (H t₀ width : ℝ) :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let b := t₀ + σ*width
    Fold d (timeH H b) (χ.lift b 0) ∧
    ∃ T : Line, ContDiffAt ℝ ∞ T 0 ∧ T 0 = b ∧ deriv T 0 = 0 ∧
      width * iteratedDeriv 2 T 0 = σ/(4*χ.coeff b) ∧
      ∀ᶠ μ in 𝓝 (0 : ℝ), ∃ X, χ.level (T μ) X = μ ∧ X^2 = (T μ - t₀)^2 - width^2

/-- One entire closed window. The same e bounds a relative error at every root,
including X=0. The gap and the equality in (1.7) carry no asymptotic error. -/
def Diagram (d : Data N) (D : Set (E N)) (B : ℝ) (M : ℕ) (θ H r c η δ a e : ℝ)
    (n : ℕ) (χ : Chart N) :=
  Embeds d {z | |z.1| ≤ r ∧ root c η δ z.1 z.2} χ.lift ∧
  (∀ t : ℝ, |t| ≤ r →
    let h := timeH H t
    ContDiffAt ℝ ∞ χ.shift t ∧ ContDiffAt ℝ ∞ χ.coeff t ∧
    0 < χ.coeff t ∧ |χ.coeff t - a^2| ≤ e ∧
    ExactSlice d D B M θ h (root c η δ t) (χ.lift t) ∧
    ∀ X, root c η δ t X →
      let u := χ.lift t X
      let μ := χ.level t X
      SignedInertia d h u n X ∧ Nearest d h u μ ∧ |μ - 2*a*X| ≤ e*|X| ∧
        (X ≠ 0 → 0 < μ*X)) ∧
  (η < 0 → Separation χ H r c η δ a) ∧
  (η = 0 → Crossing d χ (c*δ)) ∧
  (0 < η → Curvature d χ H (c*δ) (δ*Real.sqrt η))

/-- The quantifier over the full infinite code lies after all common choices
(including one uniform null error sequence). -/
def Prescribed (d : Data N) (D : Set (E N)) (w : Windows) (p : Code → Field N)
    (offset : ℕ → ℕ) (a : ℝ) (charts : Code → ℕ → Chart N) :=
  w.valid ∧ ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ z j, Diagram (d.mean (p z)) D w.B w.M 0 (w.H j) ((w.H j)^w.power)
      (center z j) (kind z j) (w.δ j) a (e j) (offset j) (charts z j)

/-- Extra isolation by the fixed exponent in (7.1). -/
def IsolatedTrue (d : Data N) (w : Windows) (p : Code → Field N)
    (charts : Code → ℕ → Chart N) (L : ℝ) :=
  ∀ z j, ∀ t : ℝ, |t| ≤ (w.H j)^w.power → ∀ X,
    root (center z j) (kind z j) (w.δ j) t X →
      OnlyLevel (d.mean (p z)) (timeH (w.H j) t) ((charts z j).lift t X)
        ((w.H j)^L/3) ((charts z j).level t X)

def shell (N : ℕ) : Data N :=
  ⟨{x | 1/2 < ‖x‖ ∧ ‖x‖ < 3/2}, 0, fun x => ‖x‖-1, 1/5⟩

def sphere (N : ℕ) := {x : E N | ‖x‖ = 1}

def offset (N l : ℕ) :=
  let m := N-1
  Nat.choose (l+m-1) m + Nat.choose (l+m-2) m

def Degrees (H : ℕ → ℝ) (l : ℕ → ℕ) :=
  StrictMono l ∧ (∀ j, 0 < l j ∧ Even (l j)) ∧
  ∃ c > 0, ∃ C > 0, ∀ j, c ≤ H j * l j ∧ H j * l j ≤ C

def FreePair (d : Data N) :=
  ∀ g : E N ≃ₗᵢ[ℝ] E N,
    (∀ x ∈ d.closed, d.p (g x) = d.p x ∧ d.q (g x) = d.q x) → ∀ x, g x = x

def FreeSolution (d : Data N) (u : Field N) :=
  (∀ g : E N ≃ₗᵢ[ℝ] E N, (∀ x ∈ d.closed, u (g x) = u x) → ∀ x, g x = x) ∧
  ∀ y : E N, ∃ x ∈ d.Ω, ∃ z ∈ d.Ω, dist x y = dist z y ∧ u x ≠ u z

def Upper (d : Data N) (h : ℝ) (u : Field N) :=
  Solves d h u ∧ ProfileSign d ∅ u ∧ Stable d h u ∧
  ∀ v, Solves d h v → Semistable d h v → Same d v u

def ShellExtras (d : Data N) (w : Windows) :=
  FreePair d ∧ (∃ O, IsOpen O ∧ frontier d.Ω ⊆ O ∧ EqOn d.p 0 (O ∩ d.closed)) ∧
  (∀ j, ∀ t : ℝ, |t| ≤ (w.H j)^w.power →
    let h := timeH (w.H j) t
    ∃ v, Upper d h v ∧ Member d w.B w.M 0 h v ∧
      ∀ u, Member d w.B w.M 0 h u → FreeSolution d u ∧
        (Same d u v ∨ Layer d d.surface w.B w.M 0 h u))

/-- Quantified data of Theorem 1.2, with no preselected reference, code or modes. -/
def ShellFamily (v : Normal) (N : ℕ) (U : Set (Field N)) :=
  let d := shell N
  Geometry d ∧ d.surface = sphere N ∧
  ∃ w : Windows, ∃ l : ℕ → ℕ, ∃ p : Code → Field N, ∃ charts : Code → ℕ → Chart N,
    Degrees w.H l ∧ Injection d U p ∧
    (∀ z z', ∀ x ∈ d.closed, ‖x‖ ≤ 1 → p z x = p z' x) ∧
    Prescribed d d.surface w p (fun j => offset N (l j)) v.a charts ∧
    (∀ z, ShellExtras (d.mean (p z)) w) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z, ∃ u, Upper (d.mean (p z)) h u

end Corner
