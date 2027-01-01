module
public import Resonant.Reference.Panel

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {D : Set (E N)} {H : Coeff N}
variable {P Q : E N × ℝ → Line}

/-- Successively remove the value at the central surface. The factor r = h s
shifts the remaining term forward by one power of h. -/
def moving (T : Collar d) (W : Coeff N) : ℕ → E N × ℝ → Line
  | 0 => via T (W 0)
  | j+1 => via T (W (j+1)) + time _ * peel (moving T W j)

def central (T : Collar d) (W : Coeff N) : Coeff N :=
  fun i y => moving T W i (y,0)

def carry (T : Collar d) (W : Coeff N) (j : ℕ) :=
  time _ * peel (moving T W j)

lemma index_bound (i : ℕ) : idx i ≤ 1 := by
  match i with
  | 0 => exact le_rfl
  | 1 => exact neg_le_self zero_le_one
  | i+2 => exact zero_le_one

lemma Tube.moving (hw : Tube v d D T W) (hd : Geometry d) (i : ℕ) :
    Both (chart T) (i+1) (RefBuild.moving T W i) := by
  induction i with
  | zero =>
    simp only [RefBuild.moving,Nat.cast_zero,zero_add]
    exact via_both hd (hw.bound 0)
  | succ i ih =>
    have hh := (panel_time T).mul (peel_both ih) (chart_open T)
    exact ((via_both hd (hw.bound _)).mono ((index_bound _).trans (by omega))).plus
      (hh.mono (by omega)) (chart_open T)

lemma Tube.carry (hw : Tube v d D T W) (hd : Geometry d) (i : ℕ) :
    Both (chart T) (i+2) (RefBuild.carry T W i) :=
  ((panel_time T).mul (peel_both (hw.moving hd i)) (chart_open T)).mono (by omega)

lemma Tube.centered (hw : Tube v d D T W) (hd : Geometry d) (i : ℕ) :
    Both (region T) (i+1) (central T W i) := by
  intro σ hσ
  refine pull_symbol (u := RefBuild.moving T W i) (A := fun y => (y,0))
    (hw.moving hd i σ hσ) (region_open T)
    (fun _ _ => contDiffAt_id.prodMk contDiffAt_const) (fun _ hz => ⟨hz,?_⟩)
  change |(0:ℝ)| < T.R
  rw [abs_zero]
  exact T.pos hd

lemma Tube.central_lead (hw : Tube v d D T W) (hd : Geometry d) (hD : Label d D)
    (hy : y ∈ d.surface) (s : ℝ) : central T W 0 y s = W₀ v d D y s := by
  simp only [central,RefBuild.moving,via,Function.comp_apply,T.X_base hd hy,hw.at_surface hd hD hy]

lemma Tube.central_smooth (hw : Tube v d D T W) (hd : Geometry d) (i : ℕ)
    (hy : y ∈ d.surface) (s : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (central T W i)) (y,s) :=
  (hw.centered hd i).reg y (T.near hd hy).self_of_nhds s

lemma br_le (s : ℝ) : 1+|s| ≤ 2 * Real.sqrt (1+s^2) := by
  have h : 0 ≤ 1+s^2 := by positivity
  have ha : |s| ≤ Real.sqrt (1+s^2) :=
    (Real.le_sqrt (abs_nonneg _) h).mpr (by rw [sq_abs]; linarith)
  have hb : 1 ≤ Real.sqrt (1+s^2) :=
    (Real.le_sqrt zero_le_one h).mpr (by nlinarith [sq_nonneg s])
  linarith

lemma Tube.central_bound (hw : Tube v d D T W) (hd : Geometry d) (i : ℕ) :
    ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ,
      |central T W i y s| ≤ C * (Real.sqrt (1+s^2))^(i+1) := by
  have hk : d.surface ⊆ region T := fun _ hy => (T.near hd hy).self_of_nhds
  obtain ⟨C,hC,hb⟩ := (hw.centered hd i).bound.weight hk hd.surface_compact
  refine ⟨C*2^(i+1),by positivity,fun y hy s => (hb y hy s).trans ?_⟩
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (br_le s) _) hC.le


lemma Tube.carry_eq (hw : Tube v d D T W) (hd : Geometry d)
    (hz : (y,h*s) ∈ chart T) (j : ℕ) :
    RefBuild.moving T W j (y,h*s) s = central T W j y s + h * RefBuild.carry T W j (y,h*s) s := by
  have he := peel_eq (hw.moving hd j).reg (chart_star T) hz s
  simp only [central,RefBuild.carry,Pi.mul_apply,time]
  rw [he,mul_assoc]

lemma Tube.central_sum (hw : Tube v d D T W) (hd : Geometry d)
    (hy : y ∈ d.surface) (hs : |h*s| < T.R) (l : ℕ) :
    trunc l h (value W (d.atR y (h*s)) s) =
      trunc l h (value (central T W) y s) + h^(l+1) * RefBuild.carry T W l (y,h*s) s := by
  have hz : (y,h*s) ∈ chart T := ⟨(T.near hd hy).self_of_nhds,hs⟩
  induction l with
  | zero =>
    simpa [trunc,value,RefBuild.moving,via_value hd T hy] using hw.carry_eq hd hz 0
  | succ l ih =>
    have he := hw.carry_eq hd hz (l+1)
    simp only [RefBuild.moving,Pi.add_apply,via_value hd T hy] at he
    change W (l+1) (d.atR y (h*s)) s + RefBuild.carry T W l (y,h*s) s = _ at he
    unfold trunc at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f := fun i =>
      h^i * value (central T W) y s i),ih]
    simp only [value]
    linear_combination (h^(l+1)) * he

lemma Tube.inner_trunc (hw : Tube v d D T W) (hd : Geometry d)
    (hy : y ∈ d.surface) (hs : |h*s| < T.R) (hh : 0 < h) (hl : l ≤ k) :
    innerSum T.ρ W k h (d.atR y (h*s)) - trunc l h (value (central T W) y s) =
      h^(l+1) * RefBuild.carry T W l (y,h*s) s +
      ∑ i ∈ Finset.Ico (l+1) (k+1), h^i * via T (W i) (y,h*s) s := by
  rw [innerSum,(T.inverse _ hy _ hs).1,mul_div_cancel_left₀ _ hh.ne',
    Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hl)]
  simp only [via_value hd T hy]
  have he := hw.central_sum hd hy hs l
  simp only [trunc,value] at he ⊢
  linarith only [he]

end Corner.RefBuild
