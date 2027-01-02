module
public import Resonant.PulseMatch.Core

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
variable (c₀ : Setting v d p R₁ W₁)


def fullZ (p : Pulses N) (d : Data N) (R₁ : Refs N) (D : Set (E N)) (h : ℝ) (r : Controls) :=
  Z (p.dataAt d r) (R₁ (p.dataAt d r) D) h

include c₀
open Zoom

lemma leading {s : ℝ} {a : ι → E N} {l : Filter ι} {h r : ι → ℝ} {u : ι → Controls}
    (ht : Terms p) (hl : Label d D) (hV : Reference v d D V)
    (hs : View l d a h y) (hr : Tendsto r l (𝓝 s)) (hu : ∀ i, Box (u i)) :
    Tendsto (fun i => fullZ p d R₁ D (h i) (u i) (d.atR (a i) (h i*r i))) l
      (𝓝 (2*Corner.W₀ v d D y s)) := by
  obtain ⟨W,hW⟩ := hV.2.2.2.1
  obtain ⟨C,hc,hC⟩ := inner_error c₀ ht hl 0
  have hw : Tendsto (fun i => W 0 (a i) (r i)) l (𝓝 (Corner.W₀ v d D y s)) := by
    rw [← hW.1 y hs.base s]
    exact (hW.2.1 0 y hs.base s).continuousAt.tendsto.comp (hs.tend.prodMk_nhds hr)
  have hk : Tendsto (fun i => C*h i*(1+(r i)^2)) l (𝓝 0) := by
    simpa using (hs.zero.const_mul C).mul ((hr.pow 2).const_add 1)
  let g := fun i => fullZ p d R₁ D (h i) (u i) (d.atR (a i) (h i*r i))
  have he : Tendsto (fun i => g i - 2 * W 0 (a i) (r i)) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [hs.center,hs.small.eventually hC,short_scaled hs.small hr] with i hi ha hh
    have hb := (ha _ hi _ hh _ (hu i)).1
    let e := p.dataAt d (u i)
    have hx : Corner.Expansion v e D (R₁ e D) (W₁ e D) :=
      (c₀.at_mean (g := e.p) hl (subset_wide p d ⟨_,hu i,rfl⟩)).2
    have h₀ : W₁ e D 0 (a i) (r i) = W 0 (a i) (r i) :=
      (hx.1 _ hi _).trans (hW.1 _ hi _).symm
    rw [sub_zero]
    have hi' : g i - 2 * W 0 (a i) (r i) =
        jetError e (R₁ e D) (W₁ e D) 0 (h i) (a i) (r i) := by
      simp only [jetError,Nat.zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,h₀]
      rfl
    rw [hi']
    simpa only [Nat.zero_add,pow_one,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+(r i)^2)] using hb
  simpa only [sub_add_cancel,zero_add] using he.add (hw.const_mul 2)


end Corner.PulseMatch
