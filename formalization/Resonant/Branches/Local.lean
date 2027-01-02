module
public import Resonant.Branches.Size

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

lemma increase {d : Data N} (h₀ : 0 < h) (hm : 0 < χ.M₃ d 0)
    (hr : RootEstimates d h t L e χ) (he : e ≤ a) : RootEstimates d h t L a χ := by
  refine ⟨fun y hy => ?_,fun ht => ?_⟩
  · obtain ⟨hv,hb,hs⟩ := hr.1 y hy
    exact ⟨hv,hb.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _)),hs⟩
  obtain ⟨hv,hs⟩ := hr.2 ht
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right he ?_),hs⟩
  exact div_nonneg (mul_nonneg (mul_pos h₀ (Real.exp_pos _)).le (Real.sqrt_nonneg _)) hm.le

def localChart (B : Base N) (U : Family N) (j : ℕ) (h K : ℝ)
    (F : Family N) (W : ℝ × ℝ → Field N) :=
  scalarChart B U j h (h^K) F W

structure Local (B : Base N) (U : Family N) (j : ℕ) (h L A₀ c K T q β p : ℝ)
    (F : Family N) (W : ℝ × ℝ → Field N) : Prop where
  data : Curved B U h j L A₀ c K T q β (h^(2:ℝ)) F W
  size : Size h c
  room : h^p < h^q
  tiny : Tiny (localChart B U j h K F W).m (h^p) c
  normTiny : Tiny (localChart B U j h K F W).normalized (h^p) c

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma speed : c ≤ deriv (localChart B U j h K F W).b 0 :=
  (s.data.rect.spectrum.speed 0 (abs_zero.le.trans (Real.rpow_nonneg s.size.pos.le _))).1

lemma positive : 0 < deriv (localChart B U j h K F W).b 0 := s.size.speed.trans_le s.speed

lemma m_smooth (ht : |t| ≤ h^p) : ContDiffAt ℝ ∞ (localChart B U j h K F W).m t :=
  (s.data.complete (ht.trans s.room.le)).smooth

lemma shape : let χ := localChart B U j h K F W
    Shape χ.m (h^p) (deriv χ.b 0) (h^(2:ℝ)) := by
  refine s.tiny.shape s.size.speed ?_ s.speed
  exact ⟨Real.rpow_pos_of_pos s.size.pos _,s.positive,(s.size.controls s.speed).1,
    fun _ ht => s.m_smooth ht,fun _ ht => (s.data.curvature _ (ht.trans s.room.le)).1⟩

lemma normShape : let χ := localChart B U j h K F W
    Shape χ.normalized (h^p) (deriv χ.b 0) (h^(2:ℝ)) := by
  refine s.normTiny.shape s.size.speed ?_ s.speed
  refine ⟨Real.rpow_pos_of_pos s.size.pos _,s.positive,(s.size.controls s.speed).1,?_,
    fun _ ht => (s.data.curvature _ (ht.trans s.room.le)).2⟩
  intro t ht
  have hs := s.data.scale (ht.trans s.room.le)
  exact (s.m_smooth ht).div hs.1 hs.2.1.ne'

lemma centers : Centers (localChart B U j h K F W) (h^p) h :=
  Turning.centers s.shape s.normShape (s.size.controls s.speed).2
    (fun _ ht => s.data.root (ht.trans s.room.le))

lemma roots (ht : |t| ≤ h^p) : RootEstimates B.d h t L h (localChart B U j h K F W) :=
  increase s.size.pos ((Real.rpow_pos_of_pos s.size.pos A₀).trans_le
    s.data.rect.spectrum.start.2.1) (s.data.root (ht.trans s.room.le)) s.size.accuracy

lemma spectrum :
    GraphSpectrum B.d U h L T p β (localChart B U j h K F W) (RankOne.continuation B U j h (h^K)) :=
  fun _ ht => s.data.spectrum _ (abs_le.mp ((abs_le.mpr ht).trans s.room.le))

end Local
end Corner.Turning
