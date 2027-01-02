module
public import Corner.Separation
public import Corner.Uniform
public import Corner.Tools

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Construction 7.2, freezing of the earlier controls and the two actual
responses. The initial integer J is retained after removal of a finite prefix. -/

abbrev Controls := ℕ → ℝ × ℝ
def Box (r : Controls) := ∀ i, |(r i).1| ≤ 1 ∧ |(r i).2| ≤ 1
def move (r u : Controls) (t : ℝ) : Controls := r + t • u

/-- Uniform bound with one control derivative in every sup-unit direction. -/
def SquareBound (f : Controls → ℝ) (a : ℝ) :=
  ∀ r, Box r → |f r| ≤ a ∧
    ∀ u, Box u → DifferentiableAt ℝ (fun t => f (move r u t)) 0 ∧
      |deriv (fun t => f (move r u t)) 0| ≤ a

def SquareJet (d : Data N) (f : Controls → Field N) (k : ℕ) (a : ℝ) :=
  ∀ r, Box r → Smooth d.closed (f r) ∧
    (∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k (f r) x‖ ≤ a) ∧
    ∀ u, Box u → ∃ v, FieldVariation d d.closed (fun t => f (move r u t)) v ∧
      ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k v x‖ ≤ a

def PulseTests (v : Normal) (χ₁ χ₂ : Line) (d₀ J₂ : ℝ) :=
  (∀ χ ∈ ({χ₁,χ₂} : Set Line), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ Ioi 0 ∧ ∀ s, 0 ≤ χ s) ∧
  Disjoint (tsupport χ₁) (tsupport χ₂) ∧
  d₀ = -2 * (∫ s, v.lower s * χ₁ s * (v.φ s)^2) ∧ 0 < d₀ ∧
  J₂ ≠ 0 ∧ ∃ w, ShiftedSolve v.lower (iteratedDeriv 2 χ₂) w 0 ∧
    J₂ = ∫ s, (v.φ s)^2 * w s

structure Pulses (N : ℕ) where
  H : ℕ → ℝ
  J : ℕ
  L : ℝ
  χ₁ : Line
  χ₂ : Line
  Ψ : ℕ → Field N
  e : ℕ → Field N
  f : ℕ → Field N

def Pulses.D₀ (p : Pulses N) := (N : ℝ)+p.L+5
def Pulses.S (p : Pulses N) (i : ℕ) := (p.H i) ^ (((p.J+i+N : ℕ) : ℝ) + p.D₀)
def Pulses.nu (p : Pulses N) (i : ℕ) := p.S i * (p.H i)^(-p.D₀)

def Pulses.term (p : Pulses N) (r : Controls) (i : ℕ) : Field N :=
  fun x => p.H i * (p.S i*(r i).1*p.e i x + p.nu i*(r i).2*p.f i x)

def Pulses.earlier (p : Pulses N) (d : Data N) (r : Controls) (i : ℕ) :=
  d.mean (d.p + ∑ j ∈ Finset.range i, p.term r j)

def Pulses.dataAt (p : Pulses N) (d : Data N) (r : Controls) :=
  d.mean (fun x => d.p x + ∑' i, p.term r i x)

def Annuli (d : Data N) (D : Set (E N)) (r₁ : ℝ) (p : Pulses N) :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ i,
    let H := p.H i
    let ann := d.tube D (Icc (a*H) (b*H))
    p.H (i+1) < H^2 ∧ b*p.H (i+1) < a*H ∧ b*H < r₁ ∧
    Smooth d.closed (p.e i) ∧ Smooth d.closed (p.f i) ∧
    EqOn (p.e i) 0 (d.closed \ ann) ∧ EqOn (p.f i) 0 (d.closed \ ann) ∧
    ∀ y ∈ D, ∀ t ∈ Ioo 0 d.r₀,
      let x := d.atR y t
      let ζ := (d.κ y)^(1/3 : ℝ)*t/H
      p.e i x = (d.κ y)^(-2/3 : ℝ)*p.χ₁ ζ*p.Ψ i x ∧ p.f i x = p.χ₂ ζ

def PulseFamily (d : Data N) (D : Set (E N)) (U : Family N) (γ r₁ : ℝ)
    (V : Set (Field N)) (p : Pulses N) :=
  Annuli d D r₁ p ∧
  (∃ b : ℕ → ℝ, SeqFlat p.H b ∧ ∀ i,
    Mode d (p.H i) (U (p.H i)) (b i) (p.Ψ i) ∧
    Count d (p.H i) (U (p.H i)) {b i} 1 ∧
    (∀ l, Level d (p.H i) (U (p.H i)) l → l ≠ b i → 2*(p.H i)^p.L ≤ |l|) ∧
    2*(p.H i)^γ ≤ cube d (p.Ψ i)) ∧
  (∀ r, Box r → let a := p.dataAt d r
    Smooth d.closed a.p ∧ a.p ∈ V ∧ JetEq d.surface a.p d.p ∧
      EqOn a.p d.p (d.closed \ d.tube D (Ioo 0 r₁))) ∧
  (∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ r, Box r →
    Close d k ε (p.earlier d r i).p (p.dataAt d r).p) ∧
  ∀ r, Box r → ∀ k : ℕ, ∀ ε > 0, ∀ᶠ s in 𝓝 r, Box s →
    Close d k ε (p.dataAt d s).p (p.dataAt d r).p

/-- A reference built with the earlier mean exactly as in (7.6). -/
abbrev Past (N : ℕ) := ℕ → Controls → Family N

def adjusted (p : Pulses N) (d : Data N) (A₀ : Past N) (i : ℕ) (r : Controls) : Family N :=
  fun h => (p.dataAt d r).p + (A₀ i r h - (p.earlier d r i).p)

def deltaTail (p : Pulses N) (d : Data N) (i : ℕ) (r : Controls) (h : ℝ) :=
  h • Lap ((p.dataAt d r).p - (p.earlier d r i).p)

def FrozenError (p : Pulses N) (d : Data N) (A₀ : Past N) :=
  (∀ i r, Box r → ∀ h ∈ Icc (p.H i/2) (2*p.H i),
    EqOn (residual (p.dataAt d r) (adjusted p d A₀ i r) h)
      (residual (p.earlier d r i) (A₀ i r) h - deltaTail p d i r h) d.Ω) ∧
  ∀ k l : ℕ, ∃ C > 0, ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
    let b := C * (p.H i)^(3*(p.J+i))
    SquareJet d (fun r x => logD l (fun t =>
      residual (p.earlier d r i) (A₀ i r) t x) h) k b ∧
    SquareJet d (fun r x => logD l (fun t => deltaTail p d (i+1) r t x) h) k b

def Freeze (v : Normal) (p : Pulses N) (d : Data N) (D : Set (E N)) (U : Family N)
    (A₀ : Past N) (γ p₀ : ℝ) (χ : ℕ → Controls → ScalarChart N) :=
  FrozenError p d A₀ ∧
  (∀ i r, Box r → Reference v (p.earlier d r i) D (A₀ i r) ∧
    (∀ s, Box s → (∀ j < i, r j = s j) → A₀ i r = A₀ i s)) ∧
  (∃ C > 0, ∀ᶠ i in atTop,
    let H := p.H i
    let b := H^(3*(p.J+i))
    SquareBound (fun r => (χ i r).b 0) (C*b) ∧
    ∀ r, Box r →
      let e := p.dataAt d r
      let R := adjusted p d A₀ i r
      norm₂ d ((χ i r).ψ 0 - p.Ψ i) ≤ b ∧ H^γ ≤ (χ i r).M₃ d 0 ∧
      (∃ n, Count d H (U H) (Iio (-(H^p.L))) n ∧ Count e H (R H) (Iio (-(H^p.L))) n) ∧
      (∀ l, Level e H (R H) l → l ≠ (χ i r).b 0 → H^p.L ≤ |l|) ∧
      ∀ t : ℝ, |t| ≤ H^p₀ →
        ContinueMode e R H t (χ i r).toRealChart ∧
        ∀ l, Level e (timeH H t) (R (timeH H t)) l →
          l ≠ (χ i r).b t → H^p.L/2 ≤ |l-(χ i r).b t|) ∧
  ∀ k l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop,
    ∀ t : ℝ, |t| ≤ (p.H i)^p₀ / (if l = 0 then 1 else 2) →
    ∀ r u, Box r → Box u →
      DifferentiableAt ℝ (fun a => iteratedDeriv l (χ i (move r u a)).b t) 0 ∧
      |deriv (fun a => iteratedDeriv l (χ i (move r u a)).b t) 0| ≤ C*(p.H i)^K ∧
      ∃ w, FieldVariation d d.closed
          (fun a y => iteratedDeriv l (fun s => (χ i (move r u a)).ψ s y) t) w ∧
        ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k w x‖ ≤ C*(p.H i)^K

def Responses (p : Pulses N) (d : Data N) (a d₀ J₂ pwr : ℝ)
    (χ : ℕ → Controls → ScalarChart N) :=
  ∀ ε > 0, ∀ᶠ i in atTop,
    SquareBound (fun r => (χ i r).m 0 / (p.S i * (χ i r).M₃ d 0) - d₀*(r i).1) ε ∧
    SquareBound (fun r => deriv (χ i r).m 0 / p.nu i + 2*a*J₂*(r i).2) ε ∧
    ∀ t : ℝ, |t| ≤ (p.H i)^pwr →
      SquareBound (fun r => iteratedDeriv 2 (χ i r).m t + 2*a^2) ε

/-- (7.20). The slope uses an integral, so it specializes to the derivative
when the half-distance is zero. Both equations use the same entire control. -/
def Targets (p : Pulses N) (χ : ℕ → Controls → ScalarChart N)
    (a ε : ℝ) (z : Code) (r : Controls) (i : ℕ) :=
  let δ := ε*p.nu i
  let t₀ := center z i * δ
  let half := δ * Real.sqrt (max (kind z i) 0)
  let target := a^2*δ^2*min (kind z i) 0
  let m := (χ i r).m
  let s := (χ i r).s
  (m (t₀+half) + m (t₀-half))/2 = target*s t₀ ∧
    (∫ y in (-1 : ℝ)..1, deriv m (t₀+y*half))/2 = target*deriv s t₀

/-- The normalized pair in (7.20). The integral remains a genuine
first divided difference at coincident endpoints. -/
def targetMap (p : Pulses N) (d : Data N) (χ : ℕ → Controls → ScalarChart N)
    (a ε : ℝ) (i : ℕ) (z : Code) (r : Controls) :=
  let δ := ε*p.nu i
  let t₀ := center z i * δ
  let half := δ * Real.sqrt (max (kind z i) 0)
  let target := a^2*δ^2*min (kind z i) 0
  let m := (χ i r).m
  let s := (χ i r).s
  (((m (t₀+half) + m (t₀-half))/2 - target*s t₀) / (p.S i * (χ i r).M₃ d 0),
    ((∫ y in (-1 : ℝ)..1, deriv m (t₀+y*half))/2 - target*deriv s t₀) / p.nu i)

def TargetBounds (p : Pulses N) (d : Data N) (χ : ℕ → Controls → ScalarChart N)
    (a d₀ J₂ ε : ℝ) :=
  (∀ i, ContinuousOn (Function.uncurry (targetMap p d χ a ε i))
    (univ ×ˢ {r | Box r})) ∧
  ∀ η > 0, ∀ᶠ i in atTop, ∀ z,
    let f := targetMap p d χ a ε i z
    SquareBound (fun r => (f r).1 - d₀*(r i).1) η ∧
    SquareBound (fun r => (f r).2 + 2*a*J₂*(r i).2 + 2*a^2*ε*center z i) η

def Interpolate (p : Pulses N) (χ : ℕ → Controls → ScalarChart N) (a ε : ℝ) :=
  ∃ R : Code → Controls, Continuous R ∧
    ∀ z, Box (R z) ∧ (∀ i, Targets p χ a ε z (R z) i) ∧
      (∀ r, Box r → (∀ i, Targets p χ a ε z r i) → r = R z)

/-- Uniform matching to a common reference on the final compact cube.
The earlier summations may depend on i. The adjusted approximation is
used only on its scale, without imposing a global residual condition. -/
def FrozenMatch (v : Normal) (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N) :=
  let S := (p.dataAt d) '' {r | Box r}
  let Y := (fun r => (p.dataAt d r).p - d.p) '' {r | Box r}
  CompactData d S ∧ BoundedDirections d Y ∧
  (∀ r u, Box r → Box u → ∀ t ∈ Ioo (-1 : ℝ) 1,
    p.dataAt d (move r u t) = vary (p.dataAt d r) ((p.dataAt d u).p - d.p) t) ∧
  (∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i), ∀ r, Box r →
    RegularReferenceAt (p.earlier d r i) (A₀ i r) h ∧
    RegularReferenceAt (p.dataAt d r) (adjusted p d A₀ i r) h) ∧
  ∃ U W χ χb b, ReferenceBounds v S (fun _ => Y) U W χ χb b ∧
    UniformRecovery S U ∧ UniformLocalSpectrum S U U ∧
    ∀ k l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
      SquareJet d (fun r x => logD l
        (fun t => adjusted p d A₀ i r t x - U (p.dataAt d r) D t x) h) k (C*(p.H i)^K)

abbrev ControlLine := {r : Controls // Box r} × {u : Controls // Box u}

def alongControl (j : ControlLine) (a : ℝ) := move j.1.val j.2.val a

def pulsePath (p : Pulses N) (d : Data N) (A₀ : Past N)
    (χ : ℕ → Controls → ScalarChart N) (i : ℕ) (j : ControlLine) : RealPath N :=
  ⟨fun a => p.dataAt d (alongControl j a), fun a => adjusted p d A₀ i (alongControl j a),
    fun a => (χ i (alongControl j a)).toRealChart⟩

/-- After a single common finite omission, fix a usable power and all
constants before the code. Every target lies in the same chart for every
retained i. The factor in the target map is the spectral factor. -/
def PulseWindows (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N)
    (χ : ℕ → Controls → ScalarChart N) (a d₀ J₂ γ p₀ B T : ℝ) (M : ℕ) :=
  ∃ pwr > p₀, ∃ ε ∈ Ioo 0 (|J₂|/(4*a)),
    Windows.valid ⟨p.H, fun i => ε*p.nu i, pwr, M, B⟩ ∧
    (∀ i, (p.H i)^pwr ≤ (p.H i)^p₀/2) ∧
    Responses p d a d₀ J₂ pwr χ ∧ TargetBounds p d χ a d₀ J₂ ε ∧
    Interpolate p χ a ε ∧ RealPaths d.Ω p.H p.L γ T pwr (pulsePath p d A₀ χ) ∧
    ∃ b > (0 : ℝ), ∃ F : ℕ → Controls → ℝ → ℂ → ℂ,
      SpectralPaths p.H p.L T pwr b (pulsePath p d A₀ χ)
        (fun i j t => χ i (alongControl j t)) (fun i j t => F i (alongControl j t)) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i, 0 ≤ e i ∧ ∀ r, Box r →
        let R := adjusted p d A₀ i r
        ScalarWindow (p.dataAt d r) D R B M 0 (p.H i) p.L γ T pwr (e i) (χ i r) ∧
        GraphSpectrum (p.dataAt d r) R (p.H i) p.L T pwr b (χ i r) (F i r)

def PulseReduction (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (H : ℕ → ℝ) (L γ r₁ : ℝ) (V : Set (Field N)) :=
  ∃ p : Pulses N, ∃ s : ℕ → ℕ, StrictMono s ∧ p.H = H ∘ s ∧ p.L = L ∧
    PulseFamily d D U γ r₁ V p ∧
    ∃ a d₀ J₂ p₀ : ℝ, AlphaRange v d D a ∧ PulseTests v p.χ₁ p.χ₂ d₀ J₂ ∧ 0 < p₀ ∧
    Tendsto (fun i => speedForm d U (p.H i) (p.Ψ i)/2) atTop (𝓝 a) ∧
    ∃ A₀ : Past N, ∃ χ : ℕ → Controls → ScalarChart N,
      Freeze v p d D U A₀ γ p₀ χ ∧ FrozenMatch v p d D A₀ ∧
      (∀ l : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (p.H i)^p₀/2 →
        SquareBound (fun r => iteratedDeriv l (χ i r).s t) (C*(p.H i)^(-C))) ∧
      ∃ M : ℕ, 2 ≤ M ∧ ∃ B T : ℝ, 0 < B ∧ 0 < T ∧ T < M ∧
      PulseWindows p d D A₀ χ a d₀ J₂ γ p₀ B T M ∧
      ∀ᶠ pwr in atTop, p₀ < pwr ∧ Responses p d a d₀ J₂ pwr χ ∧
        ∀ ε > 0, ∀ᶠ i in atTop, ∀ r, Box r →
          ScalarWindow (p.dataAt d r) D (adjusted p d A₀ i r) B M 0 (p.H i)
            p.L γ T pwr ε (χ i r)

end Corner
