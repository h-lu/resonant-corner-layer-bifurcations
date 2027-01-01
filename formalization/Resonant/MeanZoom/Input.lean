module
public import Resonant.Annulus.Lap
public import Resonant.Means.Jets
public import Resonant.Zoom.Result

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}


def data (d : Data N) (S : Set (Field N)) := d.mean '' S

lemma jets (hs : BoundedDirections d S) (k : ℕ) :
    ∃ C > 0, ∀ p ∈ S, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k p x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := hs.2 k
  exact ⟨C,hC,fun p hp x hx => le_of_lt (by simpa only [sub_zero] using hb p hp k le_rfl x hx)⟩

open Away Annulus in
lemma local_lap (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (Lap g) x‖ ≤ cost N * ‖iteratedFDeriv ℝ (k+2) g x‖ := by
  have hd (i : Fin N) : ContDiffAt ℝ ∞ (dir g i) x :=
    Zoom.D_inf hg _
  have hl (i : Fin N) : ContDiffAt ℝ ∞ (dir (dir g i) i) x :=
    Zoom.D_inf (hd i) _
  have he : Lap g =ᶠ[𝓝 x] ∑ i, dir (dir g i) i := by
    filter_upwards [(hg.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz
    rw [Finset.sum_apply]
    exact Up.lap_d hz
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_sum_apply (fun i _ => (hl i).of_le (by simp)),cost,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => (dir_norm (hd i) k i).trans ?_
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dir_norm hg (k+1) i)
    (norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (standard i) : (E N →L[ℝ] ℝ) →L[ℝ] ℝ))


lemma mean_small (hs : BoundedDirections d S) (hp : ∀ᶠ i in l, P i ∈ S)
    (ht : Tendsto c l (𝓝 0)) : SmallJets l d c (Lap ∘ P) := by
  refine ⟨hp.mono fun _ hi _ hx => lap_inf (hs.1 _ hi _ hx),fun n ε he => ?_⟩
  obtain ⟨C,hC,hb⟩ := jets hs (n+2)
  have hh : Tendsto (fun i => |c i| * (Annulus.cost N*C)) l (𝓝 0) := by
    simpa using ht.abs.mul_const (Annulus.cost N*C)
  filter_upwards [hp,hh.eventually (Iic_mem_nhds he)] with i hi hm x hx
  exact le_trans (mul_le_mul_of_nonneg_left
    ((local_lap (hs.1 _ hi _ hx) n).trans (mul_le_mul_of_nonneg_left (hb _ hi _ hx)
      (Annulus.cost_nn _))) (abs_nonneg _)) hm

structure Stream (l : Filter ι) (d : Data N) (P : ι → Field N) : Prop where
  base : Geometry d
  pool : ∃ S, BoundedDirections d S ∧ ∀ᶠ i in l, P i ∈ S

lemma Stream.geometry (hP : Stream l d P) : ∀ᶠ i in l, Geometry (d.mean (P i)) :=
  let ⟨_,hs,hp⟩ := hP.pool
  hp.mono fun _ hi => Means.mean_geometry hP.base (hs.1 _ hi)

lemma Stream.small (hP : Stream l d P) (ht : Tendsto c l (𝓝 0)) :
    SmallJets l d c (Lap ∘ P) :=
  let ⟨_,hs,hp⟩ := hP.pool
  mean_small hs hp ht

def field (a : ι → E N) (h : ι → ℝ) (P A : ι → Field N) :=
  sample a h (fun i => (h i)⁻¹) (fun i => A i - P i)


end Corner.MeanZoom
