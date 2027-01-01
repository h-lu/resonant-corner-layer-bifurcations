module
public import Resonant.MeanZoom.Input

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

lemma matching (hP : Stream l d P) (V : View l d a h y)
    (hm : ∀ᶠ i in l, Member (d.mean (P i)) B M θ (h i) (A i)) (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → abs (field a h P A i x - |gap d a h i x|) ≤ B := by
  filter_upwards [V.strips hP.base R,V.pos,hm] with i ht hh hi x hx
  obtain ⟨z,hz,r,hr,he⟩ := ht x hx
  have h := trace_bound hi hz (abs_lt.mpr hr)
  simp only [field,sample,gap,zoom,he,Pi.sub_apply,← div_eq_inv_mul]
  rwa [abs_div,abs_of_pos hh,← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh]

lemma state_bdd (hP : Stream l d P) (V : View l d a h y)
    (hm : ∀ᶠ i in l, Member (d.mean (P i)) B M θ (h i) (A i)) : Bdd l (field a h P A) := by
  intro R
  obtain ⟨C,hc,hC⟩ := (V.gap_jets hP.base).bdd R
  refine ⟨|B|+C,by positivity,?_⟩
  filter_upwards [hC,matching hP V hm R] with i hi he x hx
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (he _ hx),hi _ hx,le_abs_self B,abs_nonneg (gap d a h i x)]

lemma state_jets (hP : Stream l d P) (V : View l d a h y)
    (hm : ∀ᶠ i in l, Member (d.mean (P i)) B M θ (h i) (A i)) : BoundedJets l (field a h P A) := by
  have ht : Local l (field a h P A) := (V.window hP.base).local_reg _
    ((hm.and hP.geometry).mono fun i hi x hx =>
      (interior_smooth hi.2 hi.1.1 x hx).sub (hi.2.mean_smooth _ (subset_closure hx)))
  have hg := V.gap_jets hP.base
  have hp := (hP.small V.zero).sample_jets (V.window hP.base)
  apply boot ht (state_bdd hP V hm)
  intro n ih
  refine (((ih.mul ih ht ht).sub ((hg.mul hg).2 n) (ht.mul ht) (hg.mul hg).1).sub
    (hp.2 n) ((ht.mul ht).sub (hg.mul hg).1) hp.1).congr ?_
  intro R
  filter_upwards [V.inside hP.base R,hm,hP.geometry] with i hi he hd x hx
  exact (state_identity hd he.1 (hi _ hx)).symm



end Corner.MeanZoom
