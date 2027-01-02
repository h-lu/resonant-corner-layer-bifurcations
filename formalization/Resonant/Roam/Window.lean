module
public import Resonant.MeanZoom.Input
public import Resonant.Mobile.Select

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


def Stream (l : Filter ι) (P : ι → Data N) : Prop :=
  ∃ S, SmoothCompactData S ∧ ∀ᶠ i in l, P i ∈ S

lemma Stream.geometry (hP : Stream l P) : ∀ᶠ i in l, Geometry (P i) :=
  let ⟨_,hs,hp⟩ := hP
  hp.mono fun _ hi => hs.1 _ hi

structure Window (l : Filter ι) (P : ι → Data N) (a : ι → E N) (h : ι → ℝ) : Prop where
  stream : Stream l P
  small : Tendsto h l (𝓝[>] 0)
  inside : ∀ R : ℝ, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → a i + h i • x ∈ (P i).Ω

namespace Window
variable (W : Window l P a h)
include W

lemma zero : Tendsto h l (𝓝 0) := W.small.mono_right nhdsWithin_le_nhds
lemma pos : ∀ᶠ i in l, 0 < h i := W.small.eventually (eventually_mem_nhdsWithin)

lemma local_reg (c : ι → ℝ) (hf : ∀ᶠ i in l, Smooth (P i).Ω (A i)) :
    Local l (sample a h c A) := by
  intro R
  filter_upwards [W.inside R,hf] with i hi hs x hx
  exact contDiffAt_const.mul ((hs _ (hi x hx)).comp (f := fun z => a i+h i • z) x
    (by fun_prop))

end Window

def SmallJets (l : Filter ι) (P : ι → Data N) (c : ι → ℝ) (A : ι → Field N) :=
  (∀ᶠ i in l, Smooth (P i).closed (A i)) ∧
  ∀ n : ℕ, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ x ∈ (P i).closed,
    |c i| * ‖iteratedFDeriv ℝ n (A i) x‖ ≤ ε

lemma SmallJets.diff (ha : SmallJets l P c A) (ht : Tendsto r l (𝓝 0)) (e : E N) :
    SmallJets l P (fun i => c i * r i) (Zoom.diff A e) := by
  let L : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hu : Tendsto (fun i => |r i| * ‖L‖) l (𝓝 0) := by simpa using ht.abs.mul_const ‖L‖
  refine ⟨ha.1.mono fun i hi x hx => D_inf (hi x hx) _,fun j ε he => ?_⟩
  filter_upwards [ha.1,ha.2 (j+1) ε he,hu.eventually (Iio_mem_nhds zero_lt_one)] with i hi hb hr x hx
  change |c i * r i| * ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ (A i)) x‖ ≤ _
  rw [abs_mul,L.iteratedFDeriv_comp_left ((hi x hx).fderiv_right (m := ∞) (by simp)) (by simp)]
  refine le_trans (mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _)
    (by positivity)) ?_
  rw [norm_iteratedFDeriv_fderiv,← mul_assoc,mul_assoc |c i|]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (le_of_lt hr))
    (norm_nonneg _)) (hb x hx)



lemma SmallJets.value (ha : SmallJets l P c A) (hx : ∀ᶠ i in l, b i ∈ (P i).closed) :
    Tendsto (fun i => c i * A i (b i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ha.2 0 (ε/2) (by positivity),hx] with i hi hb
  rw [Real.dist_eq,sub_zero,abs_mul]
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hi _ hb) (half_lt_self he)

lemma SmallJets.sample_jets (ha : SmallJets l P c A) (W : Window l P a r) :
    BoundedJets l (sample a r c A) := by
  have hb : ∀ {A : ι → Field N} {c}, SmallJets l P c A → Bdd l (sample a r c A) := by
    intro A c hs R
    refine ⟨1,one_pos,?_⟩
    filter_upwards [hs.2 0 1 one_pos,W.inside R] with i hi hw x hx
    rw [sample,zoom,abs_mul]
    simpa [Real.norm_eq_abs] using hi _ (subset_closure (hw x hx))
  refine ⟨W.local_reg _ (ha.1.mono fun i hi x hx => hi _ (subset_closure hx)),fun n => ?_⟩
  induction n generalizing A c with
  | zero => exact hb ha
  | succ n ih =>
    refine ⟨hb ha,fun v => ?_⟩
    rw [sample_diff]
    exact ih (ha.diff W.zero v)

lemma Stream.small (hP : Stream l P) (ht : Tendsto c l (𝓝 0)) :
    SmallJets l P c (fun i => Lap (P i).p) := by
  obtain ⟨S,hs,hp⟩ := hP
  refine ⟨hp.mono fun _ hi _ hx => lap_inf ((hs.1 _ hi).mean_smooth _ hx),fun n ε he => ?_⟩
  obtain ⟨C,hC,hb⟩ := Mobile.means hs (n+2)
  have hh : Tendsto (fun i => |c i| * (Annulus.cost N*C)) l (𝓝 0) := by
    simpa using ht.abs.mul_const (Annulus.cost N*C)
  filter_upwards [hp,hh.eventually (Iic_mem_nhds he)] with i hi hm x hx
  exact le_trans (mul_le_mul_of_nonneg_left
    ((MeanZoom.local_lap ((hs.1 _ hi).mean_smooth _ hx) n).trans (mul_le_mul_of_nonneg_left (hb _ hi _ hx)
      (Annulus.cost_nn _))) (abs_nonneg _)) hm

end Corner.Roam
