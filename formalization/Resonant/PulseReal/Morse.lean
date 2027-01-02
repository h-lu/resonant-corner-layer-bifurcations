module
public import Resonant.PulseReal.Background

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


variable (P₀ : PulsePanel.Patch B V W₀ p A₀ J γ K T pwr i j₀)
include q₀ P₀

lemma parametric (hz : ξ ∈ P₀.P) :
    let d := onLine B V W₀ p A₀ J i j₀
    let δ := p.H i ^ K
    ContDiffAt ℝ ∞ (fun z => (d z).param δ) ξ ∧
    ContDiffAt ℝ ∞ (fun z => (d z).span δ) ξ ∧
    ContDiffAt ℝ ∞ (fun z => (d z).mass) ξ := by
  have hx := P₀.main hz
  have hv := PulsePanel.vec_reg q₀ P₀.band hx
  have hm := ((moment_smooth B).contDiffAt.of_le (show ∞ ≤ (ω:ℕ∞ω) by simp)).comp ξ hv
  have hl := post (W := X B →L[ℝ] ℝ) (pair B) hv
  exact ⟨ScalarModel.scaled_reg (Real.rpow_pos_of_pos P₀.small.1 K)
    (PulseWindow.valid hx).2.1.oriented.2 hm (eigen_reg q₀ P₀.band hx)
    (op_reg q₀ P₀.band hx) hv (err_reg q₀ P₀.band hx) hl,hm.mul contDiffAt_const,hm⟩

lemma minimum_reg (hz : ξ ∈ P₀.P) :
    ContDiffAt ℝ ∞ (fun z => bottom (onLine B V W₀ p A₀ J i j₀ z) (p.H i^K)) ξ := by
  let d := onLine B V W₀ p A₀ J i j₀
  let δ := p.H i ^ K
  have hs := (PulseWindow.valid (P₀.main hz)).2.2
  have h0 : |(0:ℝ)| ≤ p.H i ^ T := abs_zero.le.trans (Real.rpow_nonneg P₀.small.1.le _)
  have he := parametric q₀ P₀ hz
  have hy : ContDiffAt ℝ ∞ (fun z => out (d z) δ 0) ξ :=
    ScalarModel.out_reg (p := fun z => (d z).param δ) (s := fun z => (d z).span δ)
      (q := fun _ => 0) (a := δ^5) (Morse.Strip.direct hs.tested 0 h0).coord
      he.1 he.2.1 contDiffAt_const
  have hq : (ξ,(0:ℝ)) ∈ graphOpen B V W₀ p A₀ J γ K T i j₀ := by
    refine ⟨P₀.main hz,?_⟩
    rw [abs_zero]
    exact Real.rpow_pos_of_pos P₀.small.1 _
  have hg := (graph_reg q₀ P₀.band hq).2.comp
    (f := fun z => (z,(0:ℝ))) ξ (contDiffAt_id.prodMk contDiffAt_const)
  refine ((he.2.2.mul hg).sub (hy.pow 2)).congr_of_eventuallyEq ?_
  filter_upwards [P₀.P.isOpen.eventually_mem hz] with y hy
  exact (eq_sub_of_add_eq (Morse.Strip.square
    (PulseWindow.valid (P₀.main hy)).2.2.tested h0).symm)

lemma row (ha : Around P₀ c) (ht : t ∈ timeBox (p.H i) pwr)
    (hd : (t,c) ∈ chartOpen B V W₀ p A₀ J γ K (T+1) i j₀) :
    let r := alongControl j₀ c
    Row B (p.dataAt B.d r).p (Corner.adjusted p B.d A₀ i r) (base V W₀ i r)
      (p.H i) (p.H i^K) t (p.H i^(T+1)) (atTime B V W₀ p A₀ J i r)
      (chosen B V W₀ p A₀ J K T pwr i r) := by
  have hz := ha.1 t ht
  have hf := (PulseWindow.valid (P₀.main hz)).2.1
  have hm := ha.selected t ht
  have hp := parametric q₀ P₀ hz
  have hu : ContDiffAt ℝ ∞ (fun x : ℝ => (x,c)) t := contDiffAt_id.prodMk contDiffAt_const
  have hp₁ := hp.1.comp t hu
  have hp₂ := hp.2.1.comp t hu
  have hv := mode_real hf.margin.reg hf.unit hm.1 (fun _ hy => joint_slice (hm.2.1 _ hy))
  refine ⟨equation q₀ P₀ hz,hf.oriented.2,hm.1,hv.1,hm.2.1,?_,?_,
    hp₁,hp₂,?_,fun _ hx => hm.2.2 _ (abs_le.mp hx)⟩
  · exact (PulseWindow.valid hd).2.2.tested
  · intro x hx
    exact PulseBox.good (P₀.full (ha.2 _ ht x (abs_le.mp hx)))
  intro x hx
  exact (graph_reg q₀ P₀.band (P₀.full (ha.2 _ ht x (abs_le.mp hx)))).2.comp
    (f := fun z : ℝ × ℝ => ((z.1,c),z.2)) (t,x)
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)


end Corner.PulseReal
