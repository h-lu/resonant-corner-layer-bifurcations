module
public import Resonant.PulseTrack.Frame

@[expose] public noncomputable section
namespace Corner.PulseTrack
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


def lineBase (V : Family N) (W₀ : Past N) (i : ℕ) (j : ControlLine) :=
  base V W₀ i (alongControl j 0)

lemma in_box (j : ControlLine) : Box (alongControl j 0) := by
  rw [alongControl,move_zero]
  exact j.1.2

include q₀
lemma center (i : ℕ) (j : ControlLine) :
    let Y := lineBase V W₀ i j
    Center B Y (p.H i) (J i) p.L γ (vector B Y (J i) (p.H i)) ∧
      |level B Y (J i) (p.H i)| ≤ precision p i := by
  obtain ⟨φ,hφ⟩ := (q₀.data i (in_box j)).1
  have hr := restrict_real (B := B) (classical_cont hφ.mode.1)
  have ho := PulseLine.orient hφ.reg hφ.mode hr
    ((Real.rpow_pos_of_pos hφ.reg.pos _).trans_le hφ.lower)
  dsimp only [lineBase]
  rw [vector_eq hφ.margin ho]
  refine ⟨⟨hφ.reg,hφ.margin.simple ho.1.fixed ho.1.norm,
    hφ.lower.trans_eq (pair_cube hr).symm,fun l hl => ?_⟩,hφ.small⟩
  linarith only [hφ.gap l hl,hφ.margin.pos]

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (ht : Tendsto σ R.l (𝓝 0)) (π₀ : ι → ControlLine)
include hv hI hH

lemma pot_path (ht : Tendsto σ R.l (𝓝 0)) (n : ℕ) :
    Path R σ false n (fun i t =>
      potential B (lineBase V W₀ (I i) (π₀ i)) (timeH (R.h i) t)) := by
  simp only [hH]
  exact Run.pre (σ := σ) (ContinuousLinearMap.inl ℝ ℝ ℝ)
    (potential_fields q₀ hv hI hH ht π₀ n 0).base

lemma pot_drift (ht : Cost R true σ) :
    Cost R true (fun i =>
      potential B (lineBase V W₀ (I i) (π₀ i)) (timeH (R.h i) (σ i)) -
      potential B (lineBase V W₀ (I i) (π₀ i)) (R.h i)) := by
  have h := flat_drift (f := fun i t =>
      potential B (lineBase V W₀ (I i) (π₀ i)) (timeH (R.h i) t)) ht
    (fun τ hτ => (pot_path q₀ hv hI hH π₀ (flat_zero hτ) 1).reg)
    (fun τ hτ => (pot_path q₀ hv hI hH π₀ (flat_zero hτ) 1).deriv.val)
  simpa only [time_zero] using h

theorem travel (ht : Cost R true σ) :
    Travel R B (fun i => lineBase V W₀ (I i) (π₀ i)) (fun i => J (I i)) σ p.L γ
      (fun i => vector B (lineBase V W₀ (I i) (π₀ i)) (J (I i)) (R.h i)) := by
  refine ⟨ht,.of_forall fun i => ?_,?_,?_,pot_drift q₀ hv hI hH π₀ ht,?_⟩
  · rw [hH]
    exact (center q₀ _ _).1
  · filter_upwards [eventual_band q₀.baseline.ref.1 hH (flat_zero ht)] with i hi
    rw [hH]
    have hb := Ioo_subset_Icc_self hi.2
    exact at_base q₀.past q₀.terms hb (hi.1 _ hb) _
  · have h := (pot_path q₀ hv hI hH π₀ (σ := fun _ => 0) tendsto_const_nhds 0).val
    simpa only [time_zero] using h
  intro K
  filter_upwards [hI.eventually (PulsePrep.flat_mass q₀.built.1 K)] with i hi
  rw [Real.norm_eq_abs,hH]
  exact (center q₀ _ _).2.trans hi



/-- A numerical buffer is retained before varying the control in an
open neighbourhood of the central section. -/
theorem buffered (ht : Cost R true σ) :
    ∀ᶠ i in R.l, ∀ l, l ≠ J (I i) →
      9/10 * R.h i ^ p.L ≤ |level B (lineBase V W₀ (I i) (π₀ i)) l
        (timeH (R.h i) (σ i))| := by
  have s := travel q₀ hv hI hH π₀ ht
  have hx := (flat_zero ht).rexp.pow 2
  have he := hx.eventually (Ici_mem_nhds (show 7/8 < (Real.exp 0)^2 by norm_num))
  have hd := Isolate.small (hu := s.drift.smul (mul_time R)) p.L (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [he,hd,s.initial,s.reached,R.pos] with i h₁ h₂ hi hk hp l hl
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm] at h₂
  have ha : 0 < R.h i ^ p.L := Real.rpow_pos_of_pos hp _
  have hg : 5/4 * R.h i ^ p.L ≤ |level B (lineBase V W₀ (I i) (π₀ i)) l (R.h i)| := by
    obtain ⟨_,hφ⟩ := (q₀.data (I i) (in_box (π₀ i))).1
    rw [hH]
    exact (hφ.gap l hl).le
  apply le_trans _ (neighbor_point hi.reg hk (by positivity) h₁ _ hg)
  · linarith only [ha]
  · linarith only [h₂,ha]


end Corner.PulseTrack
