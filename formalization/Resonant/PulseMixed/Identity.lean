module
public import Resonant.PulseMixed.Factors

@[expose] public noncomputable section
namespace Corner.PulseMixed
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
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


open LogBounds

def levels (p : Pulses N) (d : Data N) (A₀ : Past N) (R₁ : Refs N) (D : Set (E N))
    (l i : ℕ) (h : ℝ) (r : Controls) (x : E N) :=
  logD l (fun t => gap p d A₀ R₁ D i t r x) h

lemma slice (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (h,x)) :
    ContDiffAt ℝ ∞ (fun t => F t x) h :=
  hf.comp (f := fun t => (t,x)) h (contDiffAt_id.prodMk contDiffAt_const)

include q₀

lemma expand (hb : h ∈ grid p.H i)
    (hv : RegularReferenceAt B.d V h) (he : PulseMatch.Regular p B.d R₁ D h)
    (j : ControlLine) (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ B.d.closed) (l : ℕ) :
    let r := alongControl j t
    levels p B.d A₀ R₁ D l i h r x =
      (logField l V h x + logField l (W₀ i r) h x - logD l (fun _ => B.d.p x) 1) -
        series p B.d R₁ D l i h r x := by
  let r := alongControl j t
  have hp := grid_pos q₀.built.1 hb
  have hz : ContDiffAt ℝ ∞ (fun b => fullZ p B.d R₁ D b r x) h :=
    (contDiffAt_const.mul ((slice ((he _ _ ht).1.2 x hx)).sub contDiffAt_const)).div
      contDiffAt_id hp.ne'
  have hw : ContDiffAt ℝ ∞ (fun b => W₀ i r b x) h :=
    ((q₀.window i).joint _ hb x hx j t).comp (f := fun b => (t,b,x)) h
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hu := slice (hv.2 x hx)
  have hm : (fun b => gap p B.d A₀ R₁ D i b r x) =ᶠ[𝓝 h] fun b =>
      V b x + W₀ i r b x - B.d.p x - (b*(1/2))*fullZ p B.d R₁ D b r x := by
    filter_upwards [q₀.past.identity i hb r,lt_mem_nhds hp] with b he hb
    have h₀ : 0 < b := hb
    simp only [PulseMatch.gap,Pi.sub_apply,he,Pi.add_apply,RefBuild.fixed,fullZ,Z,final_mean]
    field_simp
    ring
  have hc : ContDiffAt ℝ ∞ (fun _ : ℝ => B.d.p x) h := contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (fun b : ℝ => b*(1/2)) h := by fun_prop
  change logD l (fun b => gap p B.d A₀ R₁ D i b r x) h = _
  rw [RefBuild.log_congr hm,RefBuild.log_sub ((hu.add hw).sub hc) (hd.mul hz),
    RefBuild.log_sub (hu.add hw) hc,RefBuild.log_add hu hw,series_eq hz l i]
  rfl

lemma levels_smooth (hr : ρ < B.d.r₀) (hb : h ∈ grid p.H i)
    (he : PulseMatch.Regular p B.d R₁ D h) (j : ControlLine)
    (ht : t ∈ Ioo (-1:ℝ) 1) (l : ℕ) :
    Smooth B.d.closed (levels p B.d A₀ R₁ D l i h (alongControl j t)) := by
  have h₁ := PulseReal.adjusted_reg q₀ hr j t hb
  have h₂ := (he j _ ht).1
  intro x hx
  exact log_smooth (F := fun b => gap p B.d A₀ R₁ D i b (alongControl j t))
    ((h₁.2 x hx).sub (h₂.2 x hx)) l



include c₀ in
theorem polynomial (hv : Calibrated v) (hr : ρ < B.d.r₀) (l k : ℕ) :
    Envelope B.d p.H k (levels p B.d A₀ R₁ D l) := by
  have hh := q₀.built.1
  have h₁ := (baseline q₀ hv l k).add B.ok hh (correction q₀ l k)
  have h₂ := h₁.sub B.ok hh (stationary B.ok p.H k l)
  have h₃ := h₂.sub B.ok hh (products q₀ c₀ k l)
  apply h₃.swap B.ok
  filter_upwards [grid_soon hh q₀.baseline.ref.1,grid_soon hh (regular c₀ q₀.terms q₀.label)]
    with i hi he h hb r u h₀ h₁
  let j : ControlLine := (⟨r,h₀⟩,⟨u,h₁⟩)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr one_pos) one_pos] with t ht
  exact ⟨fun x hx => expand q₀ hb (hi _ hb) (he _ hb) j ht hx l,
    levels_smooth q₀ hr hb (he _ hb) j ht l⟩


end Corner.PulseMixed
