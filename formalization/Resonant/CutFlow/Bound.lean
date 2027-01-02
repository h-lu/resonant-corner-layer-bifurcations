module
public import Resonant.CutFlow.Actual

@[expose] public noncomputable section
namespace Corner.CutFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Crossing
open ModeRank (ListAt amount)
open BandTransfer (density_pos)
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U Y : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {S : Fin r → Levels} {F : Fin r → Traveling}
  {a b c h t K L ρ ε δ : ℝ} {I J : Set ℝ} {q : X B}
  {A : Cluster.Spectrum β U h} {A' : Cluster.Spectrum β Y t}

lemma bound_at (G : Slice v M S β U h) {z : ℤ}
    (hz : ∀ a, ModeRank.Cut M S h a → diff β U M S h a = z)
    (hy : ClassicalField B.d (Y h)) (he : SupLE B.d (Y h - U h) (h^12))
    (hs : 2*‖β.square‖*h < 1) :
    ∃ n, Count B.d h (Y h) (Iio 0) n ∧
      |(n:ℝ) - amount M S h (Iio 0)| ≤ |(z:ℝ)| + 4*r := by
  obtain ⟨t,ht,hl,hu⟩ := G.cuts
  obtain ⟨A⟩ := Cluster.spectrum β G.base.pos G.base.field
  obtain ⟨Z⟩ := Cluster.spectrum β G.base.pos hy
  have hh := trap A Z he hs ht
  have hp := (show 0 < t from (pow_pos G.base.pos 10).trans ht).le
  have hb := hu.add G.list (neg_le_self hp)
  have hc := (G.list.band hl hu (neg_le_self hp)).2
  have h₁ := monotone G.list (neg_nonpos.mpr hp)
  have h₂ := monotone G.list hp
  have ha := hz _ hl
  have hd := hz _ hu
  unfold diff at ha hd
  refine ⟨_,plain Z,?_⟩
  have he' : |(count β Y h 0:ℤ) - amount M S h (Iio 0)| ≤ |z| + 4*r := by
    rw [abs_le]
    have hh₁ := neg_le_abs z
    have hh₂ := le_abs_self z
    omega
  exact_mod_cast he'

theorem bound (H : TubeChart.Assembly v B.d D U P M β.field)
    (G : BandRank.Models v M S F) (Y₀ : FlatChoice.Chosen B.d U Y) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ n, Count B.d h (Y h) (Iio 0) n ∧
      |(n:ℝ) - amount M S h (Iio 0)| ≤ C := by
  obtain ⟨z,hz⟩ := offset H G
  have hm : Tendsto (fun h : ℝ => 2*‖β.square‖*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2*‖β.square‖)).mul Azimuth.small
  refine ⟨|(z:ℝ)| + 4*r + 1,by positivity,?_⟩
  filter_upwards [slices H G,hz,Y₀.1,Y₀.2 (12:ℕ),hm.eventually (gt_mem_nhds zero_lt_one)]
    with h hg hd hy he hs
  rw [Real.rpow_natCast] at he
  obtain ⟨n,hn,hb⟩ := bound_at hg hd hy.2.2.1 he hs
  exact ⟨n,hn,hb.trans (le_add_of_nonneg_right zero_le_one)⟩

end Corner.CutFlow
