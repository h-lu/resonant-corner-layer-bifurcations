module
public import Resonant.Roam.Ratio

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
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

variable {t : ι → ℝ}

lemma diff_lap {i : ι} (hd : Geometry (P i)) (ht : r i = t i * h i)
    (ha : Solves (P i) (h i) (A i)) (hr : ClassicalField (P i) (R (P i) (Λ i) (h i)))
    (hx : a i + r i • x ∈ (P i).Ω) :
    Lap (sample a r c (diffR R P Λ A h) i) x =
      t i * (ratioField a h r t P A i x + ratioField a h r t P (seqR R P Λ h) i x) *
        sample a r c (diffR R P Λ A h) i x +
        c i*h i*t i^2 * resR R P Λ h i (a i+r i • x) := by
  exact error_lap (A := A) (R := R (P i) (Λ i)) (c := c) hd ht ha hr hx

variable (J : Sheet v S R)
include J
lemma Sheet.ratio_jets (H : Ratio l P a h r t) (hP : Picks l S P Λ) :
    BoundedJets l (ratioField a h r t P (seqR R P Λ h)) := by
  have hS := H.parameter.eventually J.smooth
  have ht : Local l (ratioField a h r t P (seqR R P Λ h)) := by
    apply H.toWindow.local_reg
    filter_upwards [hS,hP] with i hi hpi x hx
    exact ((hi _ hpi.1 _ hpi.2).2 x (subset_closure hx)).sub ((J.geom hpi.1).mean_smooth _ (subset_closure hx))
  have hg := H.gap_jets
  have hj : BoundedJets l (fun i (_ : E N) => t i) := .const H.small_t
  have hL : Tendsto (fun i => t i^3*h i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (H.parameter.mono_right nhdsWithin_le_nhds)
    · filter_upwards [H.hp,H.size] with i hi hs using mul_nonneg (pow_nonneg hs.2.1.le _) hi.le
    filter_upwards [H.hp,H.size] with i hi hs
    exact mul_le_of_le_one_left hi.le (pow_le_one₀ hs.2.1.le hs.2.2)
  have hp := ((J.stream hP).small hL).sample_jets H.toWindow
  have hr := J.residual_jets H hP
  apply boot ht (J.scaled_bdd H hP)
  intro n ih
  have h1 := (ih.mul ih ht ht).sub ((hg.mul hg).2 n) (ht.mul ht) (hg.mul hg).1
  have h2 := (ht.mul ht).sub (hg.mul hg).1
  refine ((((hj.2 n).mul h1 hj.1 h2).sub (hp.2 n) (hj.1.mul h2) hp.1).sub
    (hr.2 n) ((hj.1.mul h2).sub hp.1) hr.1).congr ?_
  intro L
  filter_upwards [H.inside L,H.hp,H.size,hS,hP] with i hi hh hi' hs hp' x hx
  exact (scaled_lap (R := R (P i) (Λ i)) (J.geom hp'.1) hh hi'.1 (hs _ hp'.1 _ hp'.2).1 (hi x hx)).symm

lemma Sheet.ref_jets (V : View l P d a h y) (hP : Picks l S P Λ) :
    BoundedJets l (field a h P (seqR R P Λ h)) := by
  simpa only [ratioField,field,one_div] using J.ratio_jets (V.ratio) hP

lemma Sheet.error_jets (H : Ratio l P a h r t) (hp : Picks l S P Λ)
    (hs : ∀ᶠ i in l, Solves (P i) (h i) (A i))
    (hc : ∀ᶠ i in l, c i ≠ 0) (hl : Limited l (fun i => t i / h i / c i))
    (he : SmallJets l P (fun i => c i*h i*t i^2) (resR R P Λ h))
    (hb : Bdd l (sample a r c (diffR R P Λ A h))) :
    BoundedJets l (sample a r c (diffR R P Λ A h)) := by
  have hS := H.parameter.eventually J.smooth
  have ha : Local l (sample a r c (diffR R P Λ A h)) := H.toWindow.local_reg _ (by
    filter_upwards [hs,hS,hp] with i hi hr hpi x hx
    exact (interior_smooth (J.geom hpi.1) hi x hx).sub ((hr _ hpi.1 _ hpi.2).2 x (subset_closure hx)))
  have hT : BoundedJets l (fun i (_ : E N) => t i) := .const H.small_t
  have hL : BoundedJets l (fun i (_ : E N) => t i / h i / c i) := .const hl
  have hJ := J.ratio_jets H hp
  have hW := hJ.add hJ
  have hr := he.sample_jets H.toWindow
  apply boot ha hb
  intro n ih
  have h1 := (hW.2 n).add ((hL.2 n).mul ih hL.1 ha) hW.1 (hL.1.mul ha)
  have h2 := hW.1.add (hL.1.mul ha)
  have h3 := (hT.2 n).mul h1 hT.1 h2
  have h4 := hT.1.mul h2
  refine ((h3.mul ih h4 ha).add (hr.2 n) (h4.mul ha) hr.1).congr ?_
  intro L
  filter_upwards [H.inside L,H.size,hs,hS,hc,hp] with i hi ht hu hv hc hpi x hx
  unfold delta
  rw [diff_lap (Λ := Λ) (R := R) (J.geom hpi.1) ht.1 hu (hv _ hpi.1 _ hpi.2).1 (hi x hx)]
  simp only [Pi.mul_apply,Pi.add_apply,ratioField,sample,diffR,zoom,Pi.sub_apply]
  rw [← mul_assoc (t i / h i / c i),div_mul_cancel₀ _ hc]
  ring

end Corner.Roam
