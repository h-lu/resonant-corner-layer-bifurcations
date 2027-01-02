module
public import Resonant.Reference.Local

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

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}

def scan (b : ℝ) (ρ : Field N) (Y : E N → Line) : Family N :=
  fun h => sample ρ (h^b) Y

lemma time_bound (ho : IsOpen O) (hσ : Side σ) :
    NormalODE.Symbol O σ 1 (time (E N)) := by
  refine ((cap_symbol O hσ 1).by_coeff (p := fun _ => σ)
    (fun _ _ => contDiffAt_const) ho).agree ho hσ (time_order hσ).reg ?_
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht x _
  simp [time,coeff,cap,hσ.twice,step_high _ ht.le]

lemma scan_nice (hk : K ⊆ O) (hr : Smooth O ρ) (hy : Reg O Y) (b : ℝ) :
    Nice K (scan b ρ Y) := by
  filter_upwards [small] with h hh x hx
  have ht : 0 < h^b := Real.rpow_pos_of_pos hh.1 _
  exact (hy x (hk hx) (ρ x/h^b)).comp (f := fun z : ℝ × E N => (z.2,ρ z.2/z.1^b)) (h,x)
    (contDiffAt_snd.prodMk (((hr x (hk hx)).comp (f := Prod.snd) (h,x) contDiffAt_snd).div
      (contDiffAt_fst.rpow_const_of_ne hh.1.ne') ht.ne'))

lemma scan_log (hy : Reg O Y) (hx : x ∈ O) (hh : 0 < h) (b : ℝ) :
    actD none (scan b ρ Y) h x = -b * scan b ρ (time (E N) * rd Y 1) h x := by
  have ht : 0 < h^b := Real.rpow_pos_of_pos hh _
  have hf := (hasDerivAt_const h (ρ x)).div (Real.hasDerivAt_rpow_const (p := b)
    (Or.inl hh.ne')) ht.ne'
  have hu := ((hy.slice hx).differentiable (by simp) (ρ x/h^b)).hasDerivAt.comp h hf
  refine (congrArg (h * ·) hu.deriv).trans ?_
  simp only [scan,sample,time,Pi.mul_apply,rd,iteratedDeriv_one,Real.rpow_sub hh,Real.rpow_one]
  field_simp
  ring

lemma scan_space (hr : Smooth O ρ) (hy : Reg O Y) (hx : x ∈ O) (hh : 0 < h)
    (b : ℝ) (i : Fin N) :
    actD (some i) (scan b ρ Y) h x = scan b ρ (pd Y (axis i)) h x +
      h^(-b) * df ρ (axis i) x * scan b ρ (rd Y 1) h x := by
  rw [Real.rpow_neg hh.le]
  exact sample_partial hr hy hx (h^b) _

/-- Interpolate between the scale where each spatial derivative costs b
and the outer region where each such cost is recovered by decay. -/
lemma scan_bound (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K)
    (hr : Smooth O ρ) (hσ : Side σ) (hy : NormalODE.Symbol O σ m Y)
    (hl : 0 ≤ L) (e : ℤ → ℝ) (hd : ∀ n, e n - L ≤ -b + e (n-1))
    (hb : ∀ n ≤ m, ∀ Z, Order O σ n Z → Size K (e n) (scan b ρ Z)) :
    Est K L (e m) (scan b ρ Y) := by
  intro k
  induction k generalizing m Y with
  | zero => exact ⟨scan_nice hk hr hy.reg _,hb m le_rfl Y hy.order⟩
  | succ k ih =>
    refine ⟨ih hy hb,fun o => ?_⟩
    cases o with
    | none =>
      rw [cost,sub_zero]
      have he := (time_bound ho hσ).mul (hy.line 1) ho
      rw [Nat.cast_one,show (1:ℤ)+(m-1) = m by omega] at he
      have ht := (const_est K L (-b) k).mul (ih he hb)
      rw [zero_add] at ht
      exact ht.congr (near_on hk ho fun _ hh _ hx => (scan_log hy.reg hx hh b).symm)
    | some i =>
      rw [cost]
      have hx := (ih (hy.dir ho (axis i)) hb).lower (sub_le_self _ hl) le_rfl
      have hp := ((fixed_est hc (p := df ρ (axis i)) fun _ hx =>
        NormalODE.SmoothOn.dir hr _ _ (hk hx)).loss hl)
      have hv := ih (hy.line 1) (fun n hn => hb n (by omega))
      have ht := (((hpwr_est K L (-b) k).mul (hp k)).mul hv)
      rw [add_zero] at ht
      exact (hx.add (ht.lower (hd m) le_rfl)).congr (near_on hk ho fun _ hh _ hx =>
        (scan_space hr hy.reg hx hh _ _).symm)

end Corner.RefBuild
