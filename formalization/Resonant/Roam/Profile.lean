module
public import Resonant.Roam.Sign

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


lemma View.choose_label (V : View U P d a h y) (L : ι → Set (E N)) :
    ∃ D, Label d D ∧ ∀ᶠ i in U, a i ∈ L i ↔ y ∈ D := by
  by_cases he : ∀ᶠ i in U, a i ∈ L i
  · exact ⟨d.surface,⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩,
      he.mono fun _ hi => iff_of_true hi V.base⟩
  refine ⟨∅,⟨empty_subset _,fun _ hx => False.elim hx⟩,?_⟩
  have hn : ∀ᶠ i in U, a i ∉ L i := Ultrafilter.frequently_iff_eventually.mp
    (fun hn => he (hn.mono fun _ hi => not_not.mp hi))
  exact hn.mono fun _ hi => iff_of_false hi (notMem_empty _)

lemma View.leading (V : View l P d a h y) (hv : Calibrated v) (hD : Label d D)
    (hl : ∀ᶠ i in l, Label (P i) (L i)) (ha : ∀ᶠ i in l, a i ∈ L i ↔ y ∈ D)
    (ht : Tendsto r l (𝓝 s)) :
    Tendsto (fun i => W₀ v (P i) (L i) (a i) (r i)) l (𝓝 (W₀ v d D y s)) := by
  rw [W_value V.flow.geom hD V.base]
  let F := if y ∈ D then v.lower else v.upper
  have hc : Continuous F := by
    unfold F
    split
    · exact hv.1.1.continuous
    · exact hv.2.1.1.continuous
  have hκ := V.flow.geom.positive _ V.base
  have h₁ := V.kappa.rpow_const (p := (1/3:ℝ)) (Or.inl hκ.ne')
  have h₂ := V.kappa.rpow_const (p := (2/3:ℝ)) (Or.inl hκ.ne')
  apply (h₂.mul (hc.continuousAt.tendsto.comp (h₁.mul ht))).congr'
  filter_upwards [hl,ha,V.center] with i hi he hy
  rw [W_value (V.flow.valid i) hi hy]
  simp only [Function.comp_def,F,he]

lemma sign_limit (V : View U P d a h y)
    (ho : Orders M θ) (ha : ∀ᶠ i in U, a i ∈ L i ↔ y ∈ D) (hm : ∀ᶠ i in U, Member (P i) B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign (P i) (L i) (A i)) :
    trace (d.normal y) (limF U (field a h P A)) 0 < 0 ↔ y ∈ D := by
  have he := central V ho hm
  have ht := (state_jets V hm).bdd.lim 0
  rw [trace,zero_smul]
  constructor
  · intro hl
    by_contra hn
    refine hl.not_ge (ge_of_tendsto ht ?_)
    filter_upwards [hs,V.pos,V.center,ha] with i hi hp hx hj
    simp only [field,sample,zoom,smul_zero,add_zero,Pi.sub_apply]
    exact mul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr (hi.2 _ ⟨hx,mt hj.mp hn⟩).le)
  · intro hy
    refine he.lt_of_le (le_of_tendsto ht ?_)
    filter_upwards [hs,V.pos,ha] with i hi hp hj
    simp only [field,sample,zoom,smul_zero,add_zero,Pi.sub_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (sub_nonpos.mpr (hi.1 _ (hj.mpr hy)).le)

lemma profile (V : View U P d a h y) (hv : Calibrated v)
    (ho : Orders M θ) (hD : Label d D) (ha : ∀ᶠ i in U, a i ∈ L i ↔ y ∈ D) (hm : ∀ᶠ i in U, Member (P i) B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign (P i) (L i) (A i)) (s : ℝ) :
    trace (d.normal y) (limF U (field a h P A)) s = W₀ v d D y s := by
  have ht := sign_limit V ho ha hm hs
  rw [W_value V.flow.geom hD V.base]
  rcases (entire V ho hm).classify hv (V.flow.geom.positive _ V.base) hm.exists.choose_spec.2.1 with h|h
  · rw [ite_eq_left (ht.mp h.1)]
    exact h.2 s
  · rw [ite_eq_right (mt ht.mpr h.1.not_gt)]
    exact h.2 s

lemma profile_at (V : View U P d a h y) (hv : Calibrated v)
    (ho : Orders M θ) (hD : Label d D) (ha : ∀ᶠ i in U, a i ∈ L i ↔ y ∈ D) (hm : ∀ᶠ i in U, Member (P i) B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign (P i) (L i) (A i)) (ht : Tendsto r U (𝓝 s)) :
    Tendsto (fun i => ((A i-(P i).p) ((P i).atR (a i) (h i*r i)))/h i) U (𝓝 (W₀ v d D y s)) := by
  rw [← profile V hv ho hD ha hm hs,trace]
  apply ((state_jets V hm).tend tendsto_id (ht.smul (V.normal))).congr'
  exact Eventually.of_forall fun i => by simp [field,sample,zoom,Data.atR,mul_smul,div_eq_inv_mul]

end Corner.Roam
