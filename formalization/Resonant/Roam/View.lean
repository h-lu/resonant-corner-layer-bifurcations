module
public import Resonant.Roam.Frames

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


structure Flow (l : Filter ι) (P : ι → Data N) (d : Data N) : Prop where
  stream : Stream l P
  charts : ∃ Φ Ψ, Mobile.Motion l P d Φ Ψ

lemma flow {P : ℕ → Data N} (hs : SmoothCompactData S) (hp : ∀ i, P i ∈ S) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ d, Flow (Ultrafilter.of (atTop : Filter ℕ)) (P ∘ σ) d := by
  obtain ⟨σ,hσ,d,_,Φ,Ψ,H⟩ := Mobile.extract hs hp
  exact ⟨σ,hσ,d,⟨S,hs,.of_forall fun _ => hp _⟩,Φ,Ψ,H.reindex
    (tendsto_id.mono_left (Ultrafilter.of_le _))⟩

lemma Flow.geom (H : Flow l P d) : Geometry d :=
  let ⟨_,_,M⟩ := H.charts
  M.limit

lemma Flow.valid (H : Flow l P d) (i : ι) : Geometry (P i) :=
  let ⟨_,_,M⟩ := H.charts
  M.valid i

lemma Flow.radius (H : Flow l P d) : Tendsto (fun i => (P i).r₀) l (𝓝 d.r₀) :=
  let ⟨_,_,M⟩ := H.charts
  M.radius

lemma Flow.surface (H : Flow U P d) (ha : ∀ᶠ i in U, a i ∈ (P i).surface) :
    ∃ y ∈ d.surface, Tendsto a U (𝓝 y) := by
  obtain ⟨Φ,Ψ,M⟩ := H.charts
  have hx := ha.mono fun i hi => ((M.coord i).backward _ hi.1).2.1
  obtain ⟨y,hy,ht⟩ := cluster (U := U) (a := fun i => Ψ i (a i)) M.limit.compact hx
  have he := ha.mono fun i hi => ((M.coord i).backward _ hi.1).2.2
  have hu : Tendsto a U (𝓝 y) := (M.direct hx ht 0).value.congr' he
  refine ⟨y,⟨hy,?_⟩,hu⟩
  apply tendsto_nhds_unique (track_gap M (ha.mono fun _ hi => hi.1) hu hy 0).value
  exact tendsto_const_nhds.congr' (ha.mono fun _ hi => hi.2.symm)

structure View (l : Filter ι) (P : ι → Data N) (d : Data N) (a : ι → E N)
    (h : ι → ℝ) (y : E N) : Prop where
  flow : Flow l P d
  center : ∀ᶠ i in l, a i ∈ (P i).surface
  tend : Tendsto a l (𝓝 y)
  base : y ∈ d.surface
  small : Tendsto h l (𝓝[>] 0)

namespace View
variable (V : View l P d a h y)
include V

lemma pos : ∀ᶠ i in l, 0 < h i := V.small.eventually (eventually_mem_nhdsWithin)
lemma zero : Tendsto h l (𝓝 0) := V.small.mono_right nhdsWithin_le_nhds

lemma moved {u : ι → E N} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => a i + h i • u i) l (𝓝 y) := by
  simpa using V.tend.add (V.zero.smul hu)

lemma proximity (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → dist (a i + h i • x) (a i) < (P i).r₀ := by
  have ht : Tendsto (fun i => ‖h i‖ * R) l (𝓝 0) := by simpa using V.zero.norm.mul_const R
  filter_upwards [ht.eventually_lt V.flow.radius V.flow.geom.tube.1] with i hi x hx
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
  exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_lt hi

lemma inside (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → a i + h i • x ∈ (P i).Ω := by
  filter_upwards [V.center,V.proximity R] with i hi hu x hx
  exact Mobile.ball_inside (V.flow.valid i) hi (hu _ hx) (mem_closedBall.mpr le_rfl)

lemma strips (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → a i + h i • x ∈ (P i).strip := by
  filter_upwards [V.center,V.proximity R] with i hi hu x hx
  obtain ⟨T⟩ := collar (V.flow.valid i)
  have hh := (infDist_le_dist_of_mem hi).trans_lt (hu x hx)
  obtain ⟨_,_,_,hy,he,hr,_⟩ := T.local_info _ (hh.trans T.radius)
  exact ⟨_,hy,_,abs_lt.mp (hr.trans_lt hh),he⟩

lemma window : Window l P a h := ⟨V.flow.stream,V.small,V.inside⟩

lemma frame (k : ℕ) : Germ l a y k (fun i => (P i).normal) d.normal :=
  let ⟨_,_,H⟩ := V.flow.charts
  germ_of_tracks (track_normal H V.center V.tend V.base k)

lemma normal : Tendsto (fun i => (P i).normal (a i)) l (𝓝 (d.normal y)) :=
  (V.frame 0).val

lemma kappa : Tendsto (fun i => (P i).κ (a i)) l (𝓝 (d.κ y)) :=
  let ⟨_,_,H⟩ := V.flow.charts
  (track_grad H (V.center.mono fun _ hi => hi.1) V.tend V.base.1 0).value.norm

end View

end Corner.Roam
