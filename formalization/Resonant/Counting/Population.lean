module
public import Resonant.Counting.Mass
public import Resonant.Counting.Size
public import Resonant.Crossing.Windows
public import Resonant.Outside.Test

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

lemma size_le (s : Lower d U c C h) (hn : Count d h (U h) (Iic 1) n)
    (hA : 2*(C+1) ≤ c*A) (hr : 0 < r) (hl : r^2*(C+1) ≤ 1/8)
    (hu : core d A h ⊆ d.Ω) (hs : ∀ x ∈ core d A h, closedBall x (r*h) ⊆ d.Ω) :
    n * ((r*h)^N * omega N) ≤ 8 * volume.real (core d A h) := by
  obtain ⟨a,e,he,ho⟩ := hn.1
  have hf : Frame d e := ⟨fun i => (he i).2.1,fun i => (he i).2.2.1,ho⟩
  have hp := mul_pos hr s.pos
  rw [← Outside.closed_volume (0 : E N) hp.le]
  exact hf.size s.geom (compact_core s.geom) hu hp hs
    (fun i => s.core_mass (he i).1 (he i).2 hA hu)
    (fun i => s.local_grad (he i).1 (he i).2 hl)

theorem population (hd : Geometry d) (hs : SmoothN d U) (hw : Weights d U) :
    Crossing.Population d U := by
  obtain ⟨c,hc,C,hC,hb⟩ := lower hd hs hw
  obtain ⟨A,hA,ha,r,hr,hl⟩ := local_parameters hc hC
  obtain ⟨K,hK,ht⟩ := inside hd hA hr
  have hv := Outside.omega_pos N
  refine ⟨8*K/(r^N*omega N),by positivity,?_⟩
  filter_upwards [hb,ht] with h s hm n hn
  have hi := (size_le s hn ha hr hl hm.2.1 hm.2.2).trans
    (mul_le_mul_of_nonneg_left hm.1 (by norm_num))
  have hp := s.pos
  rw [Real.rpow_neg hp.le,Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (show 0 < (r*h)^N * omega N by positivity)
  refine hi.trans_eq ?_
  rw [mul_pow,show h^N = h^(N-1)*h by
    rw [← pow_succ,Nat.sub_add_cancel hd.nontrivialDim]]
  field_simp

end Corner.Counting
