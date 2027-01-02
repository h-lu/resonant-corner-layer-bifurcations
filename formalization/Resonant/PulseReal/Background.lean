module
public import Resonant.PulseReal.Row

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
variable {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}

variable {D₀ : Values B} {Z₂ : ℝ → Values B} {G₂ : Sections N} {η₀ : Field N}


lemma add_cls (hf : ClassicalField d φ) (hg : ClassicalField d ψ) :
    ClassicalField d (φ + ψ) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using sub_classical hf (smul_field hg (-1))

include q₀
lemma mean_reg (j : ControlLine) (c : ℝ) :
    Smooth B.d.closed (p.dataAt B.d (alongControl j c)).p := by
  change Smooth B.d.closed (B.d.p + total p (Corner.move j.1.val j.2.val c))
  rw [q₀.terms.affine j.1.2 j.2.2]
  exact fun x hx => (B.ok.mean_smooth _ hx).add
    ((q₀.terms.smooth j.1.2).contDiffAt.add (contDiffAt_const.smul
      (q₀.terms.smooth j.2.2).contDiffAt))

lemma adjusted_reg (hr : ρ < B.d.r₀) (j : ControlLine) (c : ℝ)
    (ht : h ∈ Icc (p.H i/2) (2*p.H i)) :
    RegularReferenceAt (p.dataAt B.d (alongControl j c))
      (Corner.adjusted p B.d A₀ i (alongControl j c)) h := by
  have hs := ((q₀.past i).small _ ht).1 (alongControl j c)
  have hg : ClassicalField B.d (A₀ i (alongControl j c) h) :=
    ⟨fun _ hx => (regular_space hs _ hx).of_le (by simp),hs.1⟩
  have he (r : Controls) (hu : Box r) : ClassicalField B.d (Annulus.tail p r i) :=
    ⟨fun _ _ => (q₀.terms.tail_reg hu i).contDiffAt.of_le (by simp),
      q₀.terms.tail_neumann B.ok q₀.label hr q₀.built.2.1 hu i⟩
  rw [adjusted_eq]
  simp only [alongControl,q₀.terms.tail_move j.1.2 j.2.2]
  refine ⟨(add_cls hg (add_cls (he _ j.1.2) (smul_field (he _ j.2.2) c))).2,?_⟩
  have hd := (q₀.terms.tail_reg j.1.2 i).add
    ((contDiff_const (c := c)).smul (q₀.terms.tail_reg j.2.2 i))
  exact fun x hx => (hs.2 x hx).add (hd.contDiffAt.comp (h,x) contDiffAt_snd)

variable (P₀ : PulsePanel.Patch B V W₀ p A₀ J γ K T pwr i j₀)
include P₀

lemma equation (hz : ξ ∈ P₀.P) :
    Equation B (p.dataAt B.d (alongControl j₀ ξ.2)).p
      (Corner.adjusted p B.d A₀ i (alongControl j₀ ξ.2)) (PulseTrack.coeff V W₀ i j₀ ξ)
      (momentH (p.H i) ξ) (onLine B V W₀ p A₀ J i j₀ ξ) := by
  have h := PulseWindow.valid (P₀.main hz)
  have hf := h.2.1
  have he := err_lift q₀ P₀.band j₀
  refine ⟨hf.margin.reg,⟨_,at_frame hf.margin hf.unit⟩,rfl,?_,
    he.slice h.1,(he _ h.1).1⟩
  intro f
  have hu := translated q₀.past (alongControl j₀ ξ.2) (Ioo_subset_Icc_self h.1)
  funext x
  have hx := congrFun hu x
  simp only [Pi.sub_apply] at hx
  change Corner.P (p.dataAt B.d (alongControl j₀ ξ.2)) _ _ _ _ = _
  simp only [Corner.P,Lin,momentH,PulseTrack.coeff,hx]


end Corner.PulseReal
