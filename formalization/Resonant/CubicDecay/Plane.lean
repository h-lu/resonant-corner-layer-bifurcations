module
public import Resonant.CubicDecay.Identity
public import Resonant.CenterBlocks.PlaneLimit
public import Resonant.SupWave.Result

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

def Third (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, MeanWindow.Center M L h n 0 →
    ∀ {k} {e : Fin k → Packet 1}, MFrame v (CenterRank.single M) h (CenterRank.box h) e →
      ∀ x : E k, ‖x‖ ≤ 1 → ∀ J, ModelCoefficients v (CenterRank.single M) h e x J → |J 3| ≤ h^K

lemma absorb (b : ℝ) (ha : a < (n:ℝ)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), b*h^n ≤ h^a := by
  have he := (Zoom.small_power Azimuth.small (sub_pos.mpr ha)).const_mul b
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with h hh hi
  have hp : 0 < h := hi
  rw [← Real.rpow_natCast,← sub_add_cancel (n:ℝ) a,Real.rpow_add hp,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hh.le

theorem third (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A)
    (hw : Waves v M L ψ) : Third v M L := by
  intro K
  obtain ⟨j,hj⟩ := exists_nat_gt K
  obtain ⟨B,_,he⟩ := oscillation hv hd hD hm H j
  have hs : MeanWindow.Separate v M := fun ht => by simp [hm.2.1] at ht
  filter_upwards [he,absorb B hj,MeanWindow.near hv hm.1 hw H.ready.small,
    CenterRank.selected hv hm.1 hw hs] with h hh ht hn hr n hc k e hf x hx J hJ
  obtain ⟨α,ha,h₃,_⟩ := CenterBlocks.plane_coefficients (hr _ _ hc) hf hJ
  have hα : ‖α‖ ≤ 1 := by nlinarith [norm_nonneg x]
  have hb := (hh _ (hn _ _ hc) _ hα).trans ht
  rw [h₃,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans ((Complex.abs_re_le_norm _).trans hb)

theorem plane (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hc : IsConnected D₁) :
    ∃ M L ψ, PlaneModel v d₁ D₁ M ∧ Waves v M L ψ ∧ CentersLaw v M L ∧
      OnePair v M L ψ ∧ Third v M L := by
  obtain ⟨M,hm⟩ := Curve.model hv hd hD hc
  obtain ⟨L,hl⟩ := Azimuth.exists_levels hv hm.1
  obtain ⟨S,ψ,c,C,A,H⟩ := WaveGram.plane hv hd hD hm hl
  have hw := H.complete hm.2.1 hl (SupWave.expansion hv hd hD hm H)
  exact ⟨M,L,ψ,hm,hw,Centers.law hv hm.1 hw,Carrier.curve_pair hv hd hD hm hw,
    third hv hd hD hm H hw⟩

end Corner.CubicDecay
