module
public import Resonant.Roam.Oscillation
public import Resonant.Mobile.Thickness
public import Resonant.Mobile.Algebra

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


lemma germ_of_tracks {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : ι → E N → Z} {f : E N → Z} (H : Mobile.Tracks l a x k G f) : Germ l a x k G f := by
  induction k generalizing Z with
  | zero => exact ⟨H.there,H.here,H.value⟩
  | succ _ ih => exact ⟨H.there,H.here,H.value,(ih H.diff).jets⟩

lemma pull_tendsto (H : Mobile.Motion l P d Φ Ψ) (ha : ∀ᶠ i in l, a i ∈ (P i).closed)
    (ht : Tendsto a l (𝓝 x)) : Tendsto (fun i => Ψ i (a i)) l (𝓝 x) := by
  have hz : Tendsto (fun i => a i - Ψ i (a i)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ha,H.converge 0 ε hε] with i hi hu
    obtain ⟨_,hm,he⟩ := (H.coord i).backward _ hi
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply,id_eq,he,dist_zero_right]
      using hu.1 0 le_rfl _ hm
  simpa using ht.sub hz

lemma track_gap (H : Mobile.Motion l P d Φ Ψ) (ha : ∀ᶠ i in l, a i ∈ (P i).closed)
    (ht : Tendsto a l (𝓝 x)) (hx : x ∈ d.closed) (j : ℕ) :
    Mobile.Tracks l a x j (fun i => (P i).q) d.q := by
  have hh := H.gap (ha.mono fun i hi => ((H.coord i).backward _ hi).2.1)
    (pull_tendsto H ha ht) hx j
  have he := ha.mono fun i hi => ((H.coord i).backward _ hi).2.2
  exact ⟨hh.here,(he.and hh.there).mono fun i hi => hi.1 ▸ hi.2,
    fun k hk => (hh.atOrder k hk).congr' (he.mono fun i hi => by rw [hi])⟩

lemma track_grad (H : Mobile.Motion l P d Φ Ψ) (ha : ∀ᶠ i in l, a i ∈ (P i).closed)
    (ht : Tendsto a l (𝓝 x)) (hx : x ∈ d.closed) (j : ℕ) :
    Mobile.Tracks l a x j (fun i => gradient (P i).q) (gradient d.q) :=
  (track_gap H ha ht hx (j+1)).diff.map (InnerProductSpace.toDual ℝ (E N)).symm.contDiff

lemma track_normal (H : Mobile.Motion l P d Φ Ψ) (ha : ∀ᶠ i in l, a i ∈ (P i).surface)
    (ht : Tendsto a l (𝓝 y)) (hy : y ∈ d.surface) (j : ℕ) :
    Mobile.Tracks l a y j (fun i => (P i).normal) d.normal := by
  let G (z : E N) := ‖z‖⁻¹ • z
  have hg (z : E N) (hz : 0 < ‖z‖) : ContDiffAt ℝ ∞ G z :=
    ((contDiffAt_id.norm ℝ (norm_pos_iff.mp hz)).inv hz.ne').smul contDiffAt_id
  have h := track_grad H (ha.mono fun _ hi => hi.1) ht hy.1 j
  exact (Mobile.Tracks.fixed (hg _ (H.limit.positive _ hy)) h.value j
    (ha.mono fun i hi => hg _ ((H.valid i).positive _ hi))).comp h

end Corner.Roam
