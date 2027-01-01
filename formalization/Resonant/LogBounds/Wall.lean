module
public import Resonant.LogBounds.Foot
public import Resonant.Reference.RateError

@[expose] public noncomputable section
namespace Corner.LogBounds
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff RealInnerProductSpace
open RefBuild NormalODE Outside Physical
variable {N : ℕ} {d : Data N} {x y z n : E N} {K O D : Set (E N)}
    {v : Normal} {U : Family N} {Y : E N → Line}
    {χ : Line} {h r s b : ℝ}


def coeffB (d : Data N) (χ : Line) (z n : E N) (s : ℝ) :=
  -χ s * (fderiv ℝ d.m z n / rate d z)

lemma coeff_bound (hd : Geometry d) (hc : Cut χ b) :
    ∃ A > 0, ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 b,
      |coeffB d χ z n s| ≤ A := by
  obtain ⟨P⟩ := layout_exists hd
  obtain ⟨A,hA,hf⟩ := P.factor_bound hd
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
    hc.2.1.continuous.continuousOn
  refine ⟨|B| * A + 1,by positivity,fun z hz n hn s hs => ?_⟩
  have ht := hf z hz n hn 0 ⟨le_rfl,P.cut.1⟩
  rw [Layout.factor,P.cut.2.2.1.self_of_nhds,neg_one_mul,abs_neg] at ht
  rw [coeffB,abs_mul,abs_neg]
  exact (mul_le_mul ((hB _ ⟨hs.1,hs.2.le⟩).trans (le_abs_self _)) ht (abs_nonneg _)
    (abs_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

lemma wall_bound (hd : Geometry d) (hc : Cut χ b) (i : ℕ) :
    ∃ C > 0, ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 b,
      ∀ h ∈ Ioc (0:ℝ) 1,
      ContDiffAt ℝ ∞ (fun t => boundaryTerm d χ t z n s) h ∧
      |logD i (fun t => boundaryTerm d χ t z n s) h| ≤ C := by
  obtain ⟨A,hA,ha⟩ := coeff_bound hd hc
  have hp := Modes.wave 1 le_rfl 0
  obtain ⟨V,hV,he⟩ := hp.log_evolves i
  obtain ⟨B,hB,hv⟩ := hV.bounded
  refine ⟨A*B,by positivity,fun z hz n hn s hs h hh => ?_⟩
  have hb : (fun t => boundaryTerm d χ t z n s) =
      eMode (rate d z*s) (coeffB d χ z n s) (pulse 1 0) := by
    ext
    simp [boundaryTerm,eMode,eps,expo,pulse,coeffB,rate,neg_div,mul_assoc]
  rw [hb,he _ _ h hh.1,eMode,abs_mul,abs_mul,abs_of_pos (eps_pos hh.1)]
  have hle : eps h ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by unfold expo; norm_num)
  have hg := (rate_pos hd).2 z (wall_off hd hz)
  exact ⟨hp.eMode_diff hh.1 _ _,mul_le_mul
    ((mul_le_of_le_one_left (abs_nonneg _) hle).trans (ha z hz n hn s hs))
    (hv _ (div_nonneg (mul_nonneg hg.le hs.1) (eps_pos hh.1).le))
    (abs_nonneg _) hA.le⟩
end Corner.LogBounds
