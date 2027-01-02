module
public import Resonant.PulseCoeff.Select
public import Resonant.Tail.Restrict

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


def twice (p : Pulses N) (d : Data N) (r : Controls) :=
  d.mean (d.p + (2:ℝ) • total p r)

def wide (p : Pulses N) (d : Data N) := twice p d '' Pulse.cubeSet

lemma total_scale (p : Pulses N) (r : Controls) (t : ℝ) :
    total p (t • r) = t • total p r := by
  funext x
  simp only [total,Pi.smul_apply,smul_eq_mul,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [Pulses.term,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma half (hr : |a| ≤ 1) (hu : |b| ≤ 1) (ht : |t| ≤ 1) :
    |(1/2:ℝ) * (a + t*b)| ≤ 1 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h := (abs_add_le a (t*b)).trans (add_le_add hr (show |t*b| ≤ 1 by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hu))
  linarith

lemma line_mem (p : Pulses N) (d : Data N) (hr : Box r₀) (hu : Box r₁) (ht : |t| ≤ 1) :
    p.dataAt d (move r₀ r₁ t) ∈ wide p d := by
  refine ⟨(1/2:ℝ) • move r₀ r₁ t,?_,?_⟩
  · intro i
    exact ⟨half (hr i).1 (hu i).1 ht,half (hr i).2 (hu i).2 ht⟩
  · unfold twice
    rw [total_scale,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
    rfl

lemma subset_wide (p : Pulses N) (d : Data N) : dataSet p d ⊆ wide p d := by
  rintro _ ⟨r,hr,rfl⟩
  simpa [move] using line_mem p d hr hr (t := 0) (by norm_num)

lemma wide_mean (hd : Geometry d) (hf : PulseFamily d D U γ ρ Y₀ p)
    (ht : Terms p) (hr : Box r₀) : (twice p d r₀).p ∈ CollarMeans d D ρ := by
  constructor
  · intro x hx
    exact (hd.mean_smooth x hx).add (contDiffAt_const.smul (ht.smooth hr).contDiffAt)
  · rintro x ⟨hx,he⟩
    have h : (p.dataAt d r₀).p x = d.p x := (hf.2.2.1 r₀ hr).2.2.2 ⟨hx,fun h => by
      obtain ⟨y,hy,t,ht,hh⟩ := h
      exact he ⟨y,hy,t,Ioo_subset_Icc_self ht,hh⟩⟩
    rw [final_mean,Pi.add_apply,add_eq_left] at h
    change d.p x + 2 * total p r₀ x = _
    rw [h,mul_zero,add_zero]



lemma compact_wide (hd : Geometry d) (hf : PulseFamily d D U γ ρ Y₀ p) (ht : Terms p) :
    CompactData d (wide p d) := by
  obtain ⟨c,hc,hk⟩ := (compact_data hd hf).2.1
  refine ⟨?_,⟨c,hc,?_⟩,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨Means.mean_geometry hd (wide_mean hd hf ht hr).1,rfl,rfl⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact hk (p.dataAt d r) ⟨r,hr,rfl⟩
  intro e he
  choose u hu heq using he
  obtain ⟨w,hw,s,hs,hlim⟩ := Pulse.compact.tendsto_subseq hu
  refine ⟨s,hs,_,⟨w,hw,rfl⟩,fun k ε hε => ?_⟩
  filter_upwards [hlim.eventually (ht.continuous d hw k (half_pos hε))] with i hi
  rw [← heq]
  constructor
  · intro j hj x hx
    have h := hi (hu _) j hj x hx
    rw [final_mean,final_mean,add_sub_add_left_eq_sub] at h
    change ‖iteratedFDeriv ℝ j ((d.p + (2:ℝ) • total p (u (s i))) -
      (d.p + (2:ℝ) • total p w)) x‖ < ε
    change ‖iteratedFDeriv ℝ j (total p (u (s i)) - total p w) x‖ < ε/2 at h
    have hs' : ContDiff ℝ ∞ (total p (u (s i)) - total p w) :=
      (ht.smooth (hu _)).sub (ht.smooth hw)
    rw [add_sub_add_left_eq_sub,← smul_sub,
      iteratedFDeriv_const_smul_apply (hs'.contDiffAt.of_le
        (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos two_pos]
    linarith
  · change Close d k ε d.q d.q
    simp only [Close,sub_self,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact fun _ _ _ _ => hε


end Corner.PulseMatch
