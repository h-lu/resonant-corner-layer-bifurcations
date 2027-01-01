module
public import Resonant.Roam.Gap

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

def field (a : ι → E N) (h : ι → ℝ) (P : ι → Data N) (A : ι → Field N) :=
  sample a h (fun i => (h i)⁻¹) (fun i => A i - (P i).p)

lemma matching (V : View l P d a h y)
    (hm : ∀ᶠ i in l, Member (P i) B M θ (h i) (A i)) (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → abs (field a h P A i x - |gap P a h i x|) ≤ B := by
  filter_upwards [V.strips R,V.pos,hm] with i ht hh hi x hx
  obtain ⟨z,hz,r,hr,he⟩ := ht x hx
  have h := trace_bound hi hz (abs_lt.mpr hr)
  simp only [field,sample,gap,zoom,he,Pi.sub_apply,← div_eq_inv_mul]
  rwa [abs_div,abs_of_pos hh,← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh]

lemma state_bdd (V : View l P d a h y)
    (hm : ∀ᶠ i in l, Member (P i) B M θ (h i) (A i)) : Bdd l (field a h P A) := by
  intro R
  obtain ⟨C,hc,hC⟩ := V.gap_jets.bdd R
  refine ⟨|B|+C,by positivity,?_⟩
  filter_upwards [hC,matching V hm R] with i hi he x hx
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (he _ hx),hi _ hx,le_abs_self B,abs_nonneg (gap P a h i x)]

lemma state_jets (V : View l P d a h y)
    (hm : ∀ᶠ i in l, Member (P i) B M θ (h i) (A i)) : BoundedJets l (field a h P A) := by
  have ht : Local l (field a h P A) := V.window.local_reg _
    ((hm.and V.flow.stream.geometry).mono fun i hi x hx =>
      (interior_smooth hi.2 hi.1.1 x hx).sub (hi.2.mean_smooth _ (subset_closure hx)))
  have hg := V.gap_jets
  have hp := (V.flow.stream.small V.zero).sample_jets V.window
  apply boot ht (state_bdd V hm)
  intro n ih
  refine (((ih.mul ih ht ht).sub ((hg.mul hg).2 n) (ht.mul ht) (hg.mul hg).1).sub
    (hp.2 n) ((ht.mul ht).sub (hg.mul hg).1) hp.1).congr ?_
  intro R
  filter_upwards [V.inside R,hm,V.flow.stream.geometry] with i hi he hd x hx
  exact (state_identity hd he.1 (hi _ hx)).symm

lemma state_limit (V : View U P d a h y)
    (hm : ∀ᶠ i in U, Member (P i) B M θ (h i) (A i)) (x : E N) :
    Lap (limF U (field a h P A)) x =
      (limF U (field a h P A) x)^2 - (limF U (gap P a h) x)^2 := by
  have hu := state_jets V hm
  have hg := V.gap_jets
  have hp := (V.flow.stream.small V.zero).value (b := fun i => a i + h i • x)
    ((V.inside ‖x‖).mono fun _ hi => subset_closure (hi _ le_rfl))
  have he := (((hu.bdd.lim x).mul (hu.bdd.lim x)).sub
    ((hg.bdd.lim x).mul (hg.bdd.lim x))).sub hp
  simp only [sub_zero,← sq] at he
  apply tendsto_nhds_unique (hu.laplacian x)
  apply he.congr'
  filter_upwards [hm,V.inside ‖x‖,V.flow.stream.geometry] with i hi hx hd
  simp only [sq]
  exact (state_identity hd hi.1 (hx x le_rfl)).symm

end Corner.Roam
