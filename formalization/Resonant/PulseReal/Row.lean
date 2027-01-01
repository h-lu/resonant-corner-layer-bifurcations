module
public import Resonant.PulseReal.Section

@[expose] public noncomputable section
namespace Corner.PulseReal
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}

open PulseTrack Corner.Germ
variable {δ₀ : ℝ} {ξ : ℝ × ℝ}

variable {X₀ : ι → ℝ}

open PulseWindow
variable {w₀ : (ℝ × ℝ) × ℝ}

open PulseBox
variable {s₁ : ℝ × ℝ} {u₀ : (ℝ × ℝ) × ℝ}

open PulsePanel
variable {P₀ : Patch B V W₀ p A₀ J γ K T pwr i j₀}
  {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}

variable {D₀ : Values B} {Z₂ : ℝ → Values B} {G₂ : Sections N} {η₀ : Field N}


/-- A section at one logarithmic time, including the amplitude germs
at both ends of the closed strip. -/
structure Row (B : Base N) (η : Field N) (U V : Family N)
    (H δ t R : ℝ) (F : ℝ → Values B) (G : Sections N) : Prop where
  eq : Equation B η U V (timeH H t) (F t)
  mass : 0 < (F t).mass
  vec : Realizes B (G.1 t) (F t).vec
  cls : ClassicalField B.d (G.1 t)
  joint : ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry G.1) (t,y)
  test : (F t).tested δ R
  good : ∀ x : ℝ, |x| ≤ R → (F t).valid δ x
  param : ContDiffAt ℝ ∞ (fun z => (F z).param δ) t
  span : ContDiffAt ℝ ∞ (fun z => (F z).span δ) t
  scalar : ∀ x : ℝ, |x| ≤ R →
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (F z.1).scalar δ z.2) (t,x)
  rep : ∀ x : ℝ, |x| ≤ R → ∀ᶠ a in 𝓝 x,
    Realizes B (G.2 (t,a)) ((F t).profile δ a) ∧
    ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry G.2) ((t,a),y)

variable {H₀ R₁ : ℝ}
namespace Row
variable (s : Row B η₀ U V H₀ δ₀ t R₁ Z₂ G₂)
include s

lemma smooth (hr : |r| ≤ R₁) (hy : y ∈ B.d.closed) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × E N =>
      (G₂.2 z.1 - z.1.2 • G₂.1 z.1.1) z.2) ((t,r),y) ∧
    AnalyticAt ℝ (fun b => (G₂.2 (t,b) - b • G₂.1 t) y) r := by
  have hv := (s.joint y hy).comp (f := fun p : (ℝ × ℝ) × E N => (p.1.1,p.2))
    ((t,r),y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hw := (s.rep r hr).self_of_nhds.2 y hy
  have ha : ContDiffAt ℝ ω (fun b => G₂.2 (t,b) y) r := by
    refine (((Up.atVal B y).contDiff (n := ω)).contDiffAt.comp r
      (PulseBox.analytic _ (s.good _ hr))).congr_of_eventuallyEq ?_
    filter_upwards [s.rep r hr] with a ha
    exact (ha.1 ⟨_,hy⟩).trans (extn_eq _ hy).symm
  exact ⟨hw.sub (contDiffAt_fst.snd.mul hv),
    (ha.sub (contDiffAt_id.mul contDiffAt_const)).analyticAt⟩

lemma coordinate (hr : |r| ≤ R₁) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => out (Z₂ z.1) δ₀ z.2) (t,r) :=
  ScalarModel.out_reg (p := (fun z => (Z₂ z).param δ₀) ∘ Prod.fst)
    (s := (fun z => (Z₂ z).span δ₀) ∘ Prod.fst) (q := Prod.snd) (a := δ₀^5)
    ((Morse.Strip.direct s.test r hr).coord) (s.param.comp (t,r) contDiffAt_fst)
    (s.span.comp (t,r) contDiffAt_fst) contDiffAt_snd

lemma graph (hr : |r| ≤ R₁) :
    ScalarGraph (B.d.mean η₀) U H₀ t r (draw U H₀ δ₀ Z₂ G₂) := by
  have hg := s.good r hr
  have hw := (s.rep r hr).self_of_nhds
  have hs : Smooth B.d.closed (G₂.2 (t,r)) := fun y hy =>
    (hw.2 y hy).comp (f := fun z => ((t,r),z)) y (contDiffAt_const.prodMk contDiffAt_id)
  have hc := s.eq.classical hg s.vec s.cls hw.1 hs
  have he := s.eq.project hg s.vec hw.1 hc
  have hp := (pair_rep s.vec (hw.1.sub (s.vec.smul r))).symm.trans (s.eq.orth hg)
  have ha : ContDiffAt ℝ ω ((Z₂ t).scalar δ₀) r :=
    scalar_smooth contDiffAt_const contDiffAt_const contDiffAt_const
      (PulseBox.analytic _ hg) contDiffAt_id
  have hd := Morse.Strip.direct s.test r hr
  unfold ScalarGraph
  simp only [draw_w]
  refine ⟨sub_classical hc (smul_field s.cls _),hp,he.1,fun y hy =>
    he.2 _ (subset_closure hy),s.scalar r hr,ha.analyticAt,fun _ hy => s.smooth hr hy,
    s.coordinate hr,hd.derivative (Morse.Strip.horizontal s.test) (Morse.Strip.vertical s.test),
    ?_,?_⟩
  · change cube B.d (G₂.1 t) * (Z₂ t).scalar δ₀ r = _
    rw [← pair_cube s.vec]
    exact Morse.Strip.square s.test hr
  · change Same _ (lift U _ (G₂.2 (t,back (Z₂ t) δ₀ (out (Z₂ t) δ₀ r)))) _
    have hh : back (Z₂ t) δ₀ (out (Z₂ t) δ₀ r) = r := Morse.Strip.recover s.test hr
    rw [hh]
    exact fun _ _ => rfl

lemma minimum :
    Minimum (B.d.mean η₀) U H₀ t R₁ (draw U H₀ δ₀ Z₂ G₂) := by
  have hm : (draw U H₀ δ₀ Z₂ G₂).M₃ (B.d.mean η₀) t = (Z₂ t).mass := (pair_cube s.vec).symm
  unfold Minimum
  rw [hm]
  exact ⟨Morse.Strip.convex s.test,fun _ hx => s.graph hx,
    Morse.Strip.unique_min s.test,fun _ hy => Morse.Strip.roots s.test s.mass (fun _ => rfl) hy⟩

end Row


end Corner.PulseReal
