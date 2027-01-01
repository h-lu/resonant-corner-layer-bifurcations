module
public import Resonant.Zoom.Outer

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



def RightSign (d : Data N) (D' : Set (E N)) (f : Field N) (x : E N) :=
  (x ∈ D' → f x < d.p x) ∧ (x ∉ D' → d.p x < f x)

lemma close_sign (hd : Geometry d) (hv : Calibrated v) (hD : Label d D')
    (hR : Reference v d D' R) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u, SupLE d (u-R t) (t^(1+ρ)) → ProfileSign d D' u := by
  suffices hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u, SupLE d (u-R t) (t^(1+ρ)) →
      ∀ x ∈ d.surface, RightSign d D' u x by
    filter_upwards [hh] with t ht u hu
    exact ⟨fun x hx => (ht u hu x (hD.1 hx)).1 hx,fun x hx => (ht u hu x hx.1).2 hx.2⟩
  by_contra! he
  obtain ⟨h,ht,ha⟩ := exists_seq_forall_of_frequently he
  choose A hm a hy hn using ha
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨y,hy',hb⟩ := cluster (U := U) (a := a) hd.2.2.2.2.2.1 (Eventually.of_forall hy)
  have V : View U d a h y :=
    ⟨Eventually.of_forall hy,hb,hy',ht.mono_left (Ultrafilter.of_le _)⟩
  have hu : Tendsto (fun i => (A i (a i)-R (h i) (a i))/h i) U (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (small_power V.zero hρ)
    filter_upwards [V.pos] with i hi
    rw [Function.comp_apply,abs_div,abs_of_pos hi,div_le_iff₀ hi,mul_comm,← Real.rpow_one (h i)]
    simpa only [Real.rpow_one,Real.rpow_add hi,Pi.sub_apply] using hm i _ (hy i).1
  have hr := V.reference_at hR (tendsto_const_nhds (x := (0:ℝ)))
  have hs : Tendsto (fun i => (A i (a i)-d.p (a i))/h i) U (𝓝 (W₀ v d D' y 0)) := by
    have h := hu.add hr
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall fun i => by simp [Data.atR,← add_div])
  obtain ⟨h1,h2⟩ := W_sign hd hv hD hy'
  by_cases hyD : y ∈ D'
  · obtain ⟨i,hi,hj,hh⟩ := ((V.stay hd hD).and
      (V.pos.and (hs.eventually (Iio_mem_nhds (h1 hyD))))).exists
    exact hn i ⟨fun _ => sub_neg.mp (((div_lt_iff₀ hj).mp hh).trans_eq (zero_mul _)),
      fun h => (h (hi.mpr hyD)).elim⟩
  · obtain ⟨i,hi,hj,hh⟩ := ((V.stay hd hD).and
      (V.pos.and (hs.eventually (Ioi_mem_nhds (h2 hyD))))).exists
    exact hn i ⟨fun h => (hyD (hi.mp h)).elim,
      fun _ => sub_pos.mp ((div_pos_iff_of_pos_right hj).mp hh)⟩

lemma converse_single (hd : Geometry d) (hv : Calibrated v) (hD : Label d D')
    (hR : Reference v d D' R) (ho : Orders M θ) :
    ∀ᶠ B in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u, Solves d t u →
      SupLE d (u - R t) (t^(1+m₀ M θ)) → Layer d D' B M θ t u := by
  filter_upwards [strip_bounds hd hv hD hR ho,eventually_gt_atTop 0] with B hb hp
  filter_upwards [hb,outer_bound hd hR (m_pos ho),close_sign hd hv hD hR (m_pos ho)]
    with t ht hq hs f hf hc
  exact ⟨hD,⟨hf,hp,ho,ht f hf hc,hq f hc⟩,hs f hc⟩

lemma converse {P : Set (E N) → Family N} (hd : Geometry d) (hv : Calibrated v)
    (hR : References v d P) (ho : Orders M θ) : ∀ᶠ B in atTop, Converse d P B M θ := by
  let L := {D : Set (E N) // Label d D}
  let : Finite L := (labels_finite hd).to_subtype
  have ht := eventually_all.mpr fun D : L => converse_single hd hv D.2 (hR D D.2) ho
  filter_upwards [ht] with B hb
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_all.mpr hb] with t ht D hD f hf hc
  exact ht ⟨D,hD⟩ f hf (by simpa using hc)


end Corner.Zoom

