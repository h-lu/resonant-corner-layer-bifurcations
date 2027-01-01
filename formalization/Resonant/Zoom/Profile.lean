module
public import Resonant.Zoom.Components

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma View.sign_limit (V : View U d a h y) (hd : Geometry d)
    (ho : Orders M θ) (hD : Label d D') (hm : ∀ᶠ i in U, Member d B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign d D' (A i)) :
    trace (d.normal y) (limF U (state d a h A)) 0 < 0 ↔ y ∈ D' := by
  have he := V.central hd ho hm
  have ht := (V.state_jets hd hm).bdd.lim 0
  rw [trace,zero_smul]
  constructor
  · intro hl
    by_contra hn
    refine hl.not_ge (ge_of_tendsto ht ?_)
    filter_upwards [hs,V.pos,V.center,V.stay hd hD] with i hi hp hx hj
    simp only [state,sample,zoom,smul_zero,add_zero,Pi.sub_apply]
    exact mul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr (hi.2 _ ⟨hx,mt hj.mp hn⟩).le)
  · intro hy
    refine he.lt_of_le (le_of_tendsto ht ?_)
    filter_upwards [hs,V.pos,V.stay hd hD] with i hi hp hj
    simp only [state,sample,zoom,smul_zero,add_zero,Pi.sub_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (sub_nonpos.mpr (hi.1 _ (hj.mpr hy)).le)

lemma View.profile (V : View U d a h y) (hd : Geometry d) (hv : Calibrated v)
    (ho : Orders M θ) (hD : Label d D') (hm : ∀ᶠ i in U, Member d B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign d D' (A i)) (s : ℝ) :
    trace (d.normal y) (limF U (state d a h A)) s = W₀ v d D' y s := by
  have ht := V.sign_limit hd ho hD hm hs
  rw [W_value hd hD V.base]
  rcases (V.entire hd ho hm).classify hv (hd.positive _ V.base) hm.exists.choose_spec.2.1 with h|h
  · rw [ite_eq_left (ht.mp h.1)]
    exact h.2 s
  · rw [ite_eq_right (mt ht.mpr h.1.not_gt)]
    exact h.2 s

lemma View.profile_at (V : View U d a h y) (hd : Geometry d) (hv : Calibrated v)
    (ho : Orders M θ) (hD : Label d D') (hm : ∀ᶠ i in U, Member d B M θ (h i) (A i))
    (hs : ∀ᶠ i in U, ProfileSign d D' (A i)) (ht : Tendsto r U (𝓝 s)) :
    Tendsto (fun i => ((A i-d.p) (d.atR (a i) (h i*r i)))/h i) U (𝓝 (W₀ v d D' y s)) := by
  rw [← V.profile hd hv ho hD hm hs,trace]
  apply ((V.state_jets hd hm).tend tendsto_id (ht.smul (V.normal hd))).congr'
  exact Eventually.of_forall fun i => by simp [state,sample,zoom,Data.atR,mul_smul,div_eq_inv_mul]

lemma W_sign (hd : Geometry d) (hv : Calibrated v) (hD : Label d D') (hy : y ∈ d.surface) :
    (y ∈ D' → W₀ v d D' y 0 < 0) ∧ (y ∉ D' → 0 < W₀ v d D' y 0) := by
  simp only [W_value hd hD hy,mul_zero]
  have hp := Real.rpow_pos_of_pos (hd.positive y hy) (2/3:ℝ)
  constructor
  · intro h
    rw [ite_eq_left h]
    exact mul_neg_of_pos_of_neg hp hv.lower_zero
  · intro h
    rw [ite_eq_right h]
    exact mul_pos hp hv.2.2.2.1

end Corner.Zoom

