module
public import Resonant.PulsePool.Data

@[expose] public noncomputable section
namespace Corner.PulsePool
open Set Filter Topology Metric PulseEntry PulseFlat PulseBase PulseIter RefBuild PulseBatch
open PulseMatch Annulus Physical Outside
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {N n k i j l : ℕ} {d a e : Data N} {ν : Normal} {D E' K : Set (E N)}
  {x y : E N} {r s t h γ c b A B C : ℝ} {p : Pulses N} {g : Field N} {U : Family N}
  {Y : Set (Field N)} {e₀ : PulseFlat.Index}

lemma all_labels (hd : Geometry d) {F : Set (E N) → ℝ → Prop}
    (hf : ∀ D, Label d D → ∀ᶠ h in 𝓝[>] (0:ℝ), F D h) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ D, Label d D → F D h :=
  (eventually_all_finite (Zoom.labels_finite hd)).mpr hf

lemma collect (hd : Geometry d) {F : Set (E N) → ℝ → Prop}
    (hf : ∀ D, Label d D → ∃ C > (0:ℝ), F D C) :
    ∃ B > (0:ℝ), ∀ D, Label d D → ∃ C > 0, C ≤ B ∧ F D C := by
  let I := {D | Label d D}
  have : Finite I := Zoom.labels_finite hd
  choose A hA ha using fun D : I => hf D.val D.2
  obtain ⟨B,hB⟩ := Finite.exists_le A
  exact ⟨max 1 B,lt_max_of_lt_left one_pos,fun D hl =>
    ⟨A ⟨D,hl⟩,hA _,(hB _).trans (le_max_right ..),ha ⟨D,hl⟩⟩⟩

lemma together (hd : Geometry d) {F : Set (E N) → ℝ → ℝ → Prop}
    (hf : ∀ D, Label d D → ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), F D C h) :
    ∃ B > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ D, Label d D → ∃ C > 0, C ≤ B ∧ F D C h := by
  obtain ⟨B,hB,hb⟩ := collect hd hf
  refine ⟨B,hB,all_labels hd fun D hD => ?_⟩
  obtain ⟨C,hC,hCB,hc⟩ := hb D hD
  exact hc.mono fun _ he => ⟨C,hC,hCB,he⟩

lemma pair (hd : Geometry d) {F : Set (E N) → ℝ → ℝ → ℝ → Prop}
    (hf : ∀ D, Label d D → ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), F D c C h) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ D, Label d D →
      ∃ c > 0, ∃ C > 0, a ≤ c ∧ C ≤ B ∧ F D c C h := by
  let I := {D | Label d D}
  have : Finite I := Zoom.labels_finite hd
  choose c hc C hC he using fun D : I => hf D.val D.2
  obtain ⟨B,hB⟩ := Finite.exists_le fun D => max (c D)⁻¹ (C D)
  let A := max 1 B
  have ha : 0 < A := lt_max_of_lt_left one_pos
  refine ⟨A⁻¹,inv_pos.mpr ha,A,ha,all_labels hd fun D hD => ?_⟩
  let j : I := ⟨D,hD⟩
  have hu : max (c j)⁻¹ (C j) ≤ A := (hB j).trans (le_max_right ..)
  exact (he j).mono fun _ hv => ⟨c j,hc j,C j,hC j,
    (inv_le_comm₀ ha (hc j)).mpr ((le_max_left ..).trans hu),(le_max_right ..).trans hu,hv⟩


end Corner.PulsePool
