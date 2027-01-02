module
public import Resonant.PulseMatch.Equation

@[expose] public noncomputable section
namespace Corner.PulseMatch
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
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : Setting v B.d p R₁ W₁)


open FirstTrace

lemma Regular.smooth (he : Regular p d R₁ D h) (j : ControlLine)
    (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ d.closed) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E N => R₁ (p.dataAt d (alongControl j z.1)) D h z.2) (t,x) :=
  ((he j _ ht).2 _ hx).comp (t,x)
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)

include q₀

lemma extension (hv : Smooth B.d.closed (V h)) (hb : h ∈ grid p.H i) (he : Regular p B.d R₁ D h) (j : ControlLine) :
    Extension B.d.closed (fun t => gap p B.d A₀ R₁ D i h (alongControl j t))
      (fun t => gap p B.d A₀ R₁ D i h (alongControl j t)) := by
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr one_pos) one_pos] with t ht
  refine ⟨fun _ _ => rfl,fun x hx => ?_⟩
  have hs : ContDiffAt ℝ ∞ (Function.uncurry
      (fun t => gap p B.d A₀ R₁ D i h (alongControl j t))) (t,x) := by
    have hf := (he.smooth j ht hx)
    have ht₁ : ContDiffAt ℝ ∞ (fun z : ℝ × E N => total p (alongControl j z.1) z.2) (t,x) := by
      simp only [alongControl,q₀.terms.affine j.1.2 j.2.2,Pi.add_apply,Pi.smul_apply]
      exact ((q₀.terms.smooth j.1.2).contDiffAt.comp _ contDiffAt_snd).add
        (contDiffAt_fst.smul ((q₀.terms.smooth j.2.2).contDiffAt.comp _ contDiffAt_snd))
    have hw := ((q₀.window i).joint _ hb _ hx j t).comp (t,x)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    have heq (t : ℝ) := (q₀.past.identity i hb (alongControl j t)).eq_of_nhds
    simp only [Function.uncurry_def,gap,Pi.sub_apply,heq,Pi.add_apply,RefBuild.fixed]
    exact ((hv _ hx).comp (t,x) contDiffAt_snd |>.add (ht₁.add hw)).sub hf
  exact ⟨section_smooth hs,hs⟩


end Corner.PulseMatch
