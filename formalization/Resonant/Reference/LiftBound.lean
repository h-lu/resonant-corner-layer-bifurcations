module
public import Resonant.Reference.Lifted
public import Resonant.Reference.Deficit

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}
open NormalODE Outside Physical
variable {T : Collar d} {v : Normal} {W : Coeff N} {D : Set (E N)}
    {f g : Family N} {χ : Line} {P Q : E N × ℝ → Line} {p q : ℤ} {c : ℝ}

def orderWeight (p : ℤ) := fun (_ s : ℝ) => (1+|s|)^p

lemma run_fast (hd : Geometry d) (hp : Both (chart T) p P) (n : ℕ) :
    Run d .fast (orderWeight p) n (readP .fast P) := by
  induction n generalizing P with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hp.bound.weight (panel_chart hd T) (panel_compact hd)
    refine ⟨readP_reg hd hp.reg _,C,hC,?_⟩
    filter_upwards with h y hy s hs
    exact (hb _ (on_panel hy hs.1) s).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)
  | succ n ih =>
    refine ⟨ih hp,fun o => ?_⟩
    have ht := hp.dir (chart_open T) ((0:E N),1)
    cases o with
    | base e => exact (ih (hp.dir (chart_open T) (e,0))).congr (readP_base hd hp.reg _ e)
    | scale => exact (ih (ht.by_coeff (p := Prod.snd) (fun _ _ => contDiffAt_snd)
        (chart_open T))).congr (readP_fast hd hp.reg)
    | line =>
      have hh : Run d .fast 1 n (Prod.fst : TraceFn N) :=
        run_coeff (F := Prod.fst) hd (fun _ _ => contDiffAt_fst) .fast n
      exact ((hh.unit_mul (ih ht)).add (ih ((hp.line 1).mono (by omega)))).congr
        (readP_line hd hp.reg)

lemma small_side (hd : Geometry d) (hσ : Side σ)
    (hp : Symbol (chart T) σ 0 P) :
    TraceSize d (.trace σ) 1 (readP (.trace σ) P) := by
  obtain ⟨C,hC,hb⟩ := hp.order.ray (panel_chart hd T) (panel_compact hd)
  have hu : ContinuousOn (Function.uncurry P) (panel d ×ˢ Icc (-1) 1) :=
    fun _ hz => (hp.reg _ (panel_chart hd T hz.1) _).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ((panel_compact hd).prod isCompact_Icc).exists_bound_of_continuousOn hu
  refine ⟨max B C,lt_max_of_lt_right hC,?_⟩
  filter_upwards [small] with h hh y hy r hr
  have hz : (y,r) ∈ panel d := on_panel hy hr.1
  have hs : 0 ≤ σ*(r/h) := (mul_div_assoc σ r h).symm ▸ div_nonneg hr.2 hh.1.le
  change |P (y,r) (r/h)| ≤ max B C * |(1:ℝ)|
  rw [abs_one,mul_one]
  rcases le_total |r/h| 1 with he | he
  · exact (hB ((y,r),r/h) ⟨hz,abs_le.mp he⟩).trans (le_max_left _ _)
  rw [side_abs hσ hs] at he
  have hi := hb _ he _ hz
  rw [hσ.twice,zpow_zero,mul_one] at hi
  exact hi.trans (le_max_right _ _)

def fall := fun (h r : ℝ) => (1+|r/h|)⁻¹

lemma fall_side (hd : Geometry d) (hσ : Side σ)
    (hp : Symbol (chart T) σ (-1) P) :
    TraceSize d (.trace σ) fall (readP (.trace σ) P) := by
  have ht := (panel_time T σ hσ).mul hp (chart_open T)
  have he := (hp.mono (n := 0) (by decide)).plus
    ((ht.mono (n := 0) (by decide)).by_coeff (p := fun _ => σ) (fun _ _ => contDiffAt_const)
      (chart_open T)) (chart_open T)
  obtain ⟨C,hC,hb⟩ := small_side hd hσ he
  refine ⟨C,hC,?_⟩
  filter_upwards [small,hb] with h hh he y hy r hr
  have hs : 0 ≤ σ*(r/h) := by rw [← mul_div_assoc]; exact div_nonneg hr.2 hh.1.le
  have hi := he _ hy _ hr
  change |P (y,r) (r/h) + σ * ((r/h)*P (y,r) (r/h))| ≤ C * |(1:ℝ)| at hi
  change |P (y,r) (r/h)| ≤ C * |(1+|r/h|)⁻¹|
  rw [abs_one,mul_one,← mul_assoc,← one_add_mul,← side_abs hσ hs,abs_mul,
    abs_of_pos (show 0 < 1+|r/h| by positivity),mul_comm] at hi
  rw [abs_of_pos (show 0 < (1+|r/h|)⁻¹ by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hi


lemma run_trace (hd : Geometry d) (hσ : Side σ) (hp : Symbol (chart T) σ p P)
    (hb : ∀ Q, Symbol (chart T) σ p Q → TraceSize d (.trace σ) w (readP (.trace σ) Q))
    (n : ℕ) : Run d (.trace σ) w n (readP (.trace σ) P) := by
  induction n generalizing P with
  | zero => exact ⟨readP_reg hd hp.reg _,hb _ hp⟩
  | succ n ih =>
    refine ⟨ih hp,fun o => ?_⟩
    cases o with
    | base e => exact (ih (hp.dir (chart_open T) (e,0))).congr (readP_base hd hp.reg _ e)
    | scale =>
      have ht := (panel_time T σ hσ).mul (hp.line 1) (chart_open T)
      exact ((ih (ht.mono (by omega))).scale (-1)).congr (readP_trace hd hp.reg σ)
    | line =>
      rw [show stepD (.trace σ) Letter.line (readP (.trace σ) P) = 0 by
        ext; simp [stepD,vector]]
      exact run_zero ..

lemma run_bounded (hd : Geometry d) (hσ : Side σ) (hp : Symbol (chart T) σ 0 P) (n : ℕ) :
    Run d (.trace σ) 1 n (readP (.trace σ) P) :=
  run_trace hd hσ hp (fun _ hh => small_side hd hσ hh) n

lemma run_fall (hd : Geometry d) (hσ : Side σ) (hp : Symbol (chart T) σ (-1) P) (n : ℕ) :
    Run d (.trace σ) fall n (readP (.trace σ) P) :=
  run_trace hd hσ hp (fun _ hh => fall_side hd hσ hh) n

end Corner.RefBuild
