module
public import Resonant.MeanZoom.Tangential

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

lemma sign_limit (hP : Stream U d P) (V : View U d a h y)
    (ho : Orders M θ) (hD : Label d D) (hm : ∀ᶠ i in U, Member (d.mean (P i)) B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign (d.mean (P i)) D (A i)) :
    trace (d.normal y) (limF U (field a h P A)) 0 < 0 ↔ y ∈ D := by
  have he := central hP V ho hm
  have ht := (state_jets hP V hm).bdd.lim 0
  rw [trace,zero_smul]
  constructor
  · intro hl
    by_contra hn
    refine hl.not_ge (ge_of_tendsto ht ?_)
    filter_upwards [hs,V.pos,V.center,V.stay hP.base hD] with i hi hp hx hj
    simp only [field,sample,zoom,smul_zero,add_zero,Pi.sub_apply]
    exact mul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr (hi.2 _ ⟨hx,mt hj.mp hn⟩).le)
  · intro hy
    refine he.lt_of_le (le_of_tendsto ht ?_)
    filter_upwards [hs,V.pos,V.stay hP.base hD] with i hi hp hj
    simp only [field,sample,zoom,smul_zero,add_zero,Pi.sub_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (sub_nonpos.mpr (hi.1 _ (hj.mpr hy)).le)

lemma profile (hP : Stream U d P) (V : View U d a h y) (hv : Calibrated v)
    (ho : Orders M θ) (hD : Label d D) (hm : ∀ᶠ i in U, Member (d.mean (P i)) B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign (d.mean (P i)) D (A i)) (s : ℝ) :
    trace (d.normal y) (limF U (field a h P A)) s = W₀ v d D y s := by
  have ht := sign_limit hP V ho hD hm hs
  rw [W_value hP.base hD V.base]
  rcases (entire hP V ho hm).classify hv (hP.base.positive _ V.base) hm.exists.choose_spec.2.1 with h|h
  · rw [ite_eq_left (ht.mp h.1)]
    exact h.2 s
  · rw [ite_eq_right (mt ht.mpr h.1.not_gt)]
    exact h.2 s

lemma profile_at (hP : Stream U d P) (V : View U d a h y) (hv : Calibrated v)
    (ho : Orders M θ) (hD : Label d D) (hm : ∀ᶠ i in U, Member (d.mean (P i)) B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign (d.mean (P i)) D (A i)) (ht : Tendsto r U (𝓝 s)) :
    Tendsto (fun i => ((A i-P i) (d.atR (a i) (h i*r i)))/h i) U (𝓝 (W₀ v d D y s)) := by
  rw [← profile hP V hv ho hD hm hs,trace]
  apply ((state_jets hP V hm).tend tendsto_id (ht.smul (V.normal hP.base))).congr'
  exact Eventually.of_forall fun i => by simp [field,sample,zoom,Data.atR,mul_smul,div_eq_inv_mul]


theorem no_cross (hd : Geometry d) (hs : BoundedDirections d S) (B : ℝ) (ho : Orders M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ u, Member (d.mean p) B M θ h u →
      ∀ y ∈ d.surface, u y ≠ p y := by
  by_contra! he
  obtain ⟨h,ht,ha⟩ := exists_seq_forall_of_frequently he
  choose P hp A hm a hy ha using ha
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨y,hy',hb⟩ := cluster (U := U) (a := a) hd.2.2.2.2.2.1 (Eventually.of_forall hy)
  have V : View U d a h y :=
    ⟨Eventually.of_forall hy,hb,hy',ht.mono_left (Ultrafilter.of_le _)⟩
  have hm' := Eventually.of_forall (f := (U : Filter ℕ)) hm
  have hP : Stream U d P := ⟨hd,S,hs,.of_forall hp⟩
  apply central hP V ho hm'
  apply tendsto_nhds_unique ((state_jets hP V hm').bdd.lim 0)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => by simp [field,sample,zoom,ha])

lemma recover_label (hd : Geometry d) (hs : BoundedDirections d S) (B : ℝ) (ho : Orders M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ u, Member (d.mean p) B M θ h u →
      ∃! D, Label (d.mean p) D ∧ ProfileSign (d.mean p) D u :=
  (no_cross hd hs B ho).mono fun _ hi _ hp _ hm =>
    single_label (Means.mean_geometry hd (hs.1 _ hp)) hm.1.2.1 (hi _ hp _ hm)


end Corner.MeanZoom
