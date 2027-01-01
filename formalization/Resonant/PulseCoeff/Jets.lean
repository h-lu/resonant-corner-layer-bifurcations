module
public import Resonant.PulseCoeff.Panel

@[expose] public noncomputable section
namespace Corner.PulseCoeff
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' κ γ L K ε η : ℝ} {x y : E N}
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
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ}

lemma in_region (ht : Tendsto σ R.l (𝓝 0)) :
    ∀ᶠ i in R.l, (σ i,(0:ℝ)) ∈ region (R.h i) := by
  have he := ht.rexp
  rw [Real.exp_zero] at he
  filter_upwards [R.pos,he.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (1:ℝ) < 2))] with i hi hb
  change timeH (R.h i) (σ i) ∈ Ioo _ _
  rw [timeH,mul_comm 2,← mul_one_div]
  exact ⟨mul_lt_mul_of_pos_left hb.1 hi,mul_lt_mul_of_pos_left hb.2 hi⟩

variable {G₀ : ι → Controls → Family N}
  (h : ∀ᶠ i in R.l, Window B.d (G₀ i) (I i) (R.h i)) (hI : Tendsto I R.l atTop)
  (ht : Tendsto σ R.l (𝓝 0)) (π₀ : ι → ControlLine)
include h hI ht

lemma field_level (m l k : ℕ) : Away.Jets R false k (fun i =>
    levelTime (heldVec B (G₀ i) (R.h i) (π₀ i)) m l (σ i)) := by
  let G := fun i => read (clocked (G₀ i) (R.h i) (π₀ i)) m l (σ i)
  have hs : ∀ᶠ i in R.l, Smooth B.d.closed (G i) :=
    (h.and (in_region ht)).mono fun i hi => read_smooth (lift_vec hi.1 _) hi.2 m l
  refine Away.Jets.of_spatial hs ((h.and (in_region ht)).mono fun i hi =>
    read_real (lift_vec hi.1 _) hi.2 m l) (fun j => ?_) k
  refine ⟨fun i => R.h i^2,by simpa only [Real.rpow_two] using Rate.power R 2,?_⟩
  filter_upwards [h,in_region ht,hI.eventually (eventually_ge_atTop j),
    hI.eventually (eventually_ge_atTop l),hI.eventually (eventually_ge_atTop m)]
    with i hi he hj hl hm x hx
  rw [show G i = _ from read_part (G₀ i) (R.h i) (π₀ i) m l (σ i)]
  exact hi.size _ (Ioo_subset_Icc_self he) _ hj _ hl _ hm x hx _

theorem field (n k : ℕ) :
    Mixed.Fields R (fun i => (σ i,(0:ℝ))) false n k
      (fun i => heldVec B (G₀ i) (R.h i) (π₀ i)) :=
  ParamTrace.two ((h.and (in_region ht)).mono fun _ hi =>
    (lift_vec hi.1 _).smooth.contDiffAt ((region _).isOpen.mem_nhds hi.2))
    (fun l m => field_level h hI ht π₀ m l k) n


end Corner.PulseCoeff
