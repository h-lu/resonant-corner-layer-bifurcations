module
public import Resonant.Roam.Outer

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


lemma Sheet.right (J : Sheet v S R) (V : View U P d a h y)
    (hp : Picks U S P Λ) (hρ : 0 < ρ)
    (hm : ∀ᶠ i in U, SupLE (P i) (A i - seqR R P Λ h i) (h i^(1+ρ))) :
    ∀ᶠ i in U, RightSign (P i) (Λ i) (A i) (a i) := by
  obtain ⟨D,hD,hL⟩ := V.choose_label Λ
  have hu : Tendsto (fun i => (A i (a i)-seqR R P Λ h i (a i))/h i) U (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (small_power V.zero hρ)
    filter_upwards [V.pos,V.center,hm] with i hi hy hm
    rw [Function.comp_apply,abs_div,abs_of_pos hi,div_le_iff₀ hi,mul_comm,← Real.rpow_one (h i)]
    simpa only [Real.rpow_one,Real.rpow_add hi,Pi.sub_apply] using hm _ hy.1
  have hr := J.reference_at V hp hD hL (tendsto_const_nhds (x := (0:ℝ)))
  have hs : Tendsto (fun i => (A i (a i)-(P i).p (a i))/h i) U (𝓝 (W₀ v d D y 0)) := by
    have h := hu.add hr
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall fun i => by simp [Data.atR,← add_div])
  obtain ⟨h1,h2⟩ := W_sign V.flow.geom J.book.normal hD V.base
  by_cases hyD : y ∈ D
  · filter_upwards [hL,V.pos,hs.eventually (Iio_mem_nhds (h1 hyD))] with i hi hj hh
    exact ⟨fun _ => sub_neg.mp (((div_lt_iff₀ hj).mp hh).trans_eq (zero_mul _)),
      fun h => (h (hi.mpr hyD)).elim⟩
  filter_upwards [hL,V.pos,hs.eventually (Ioi_mem_nhds (h2 hyD))] with i hi hj hh
  exact ⟨fun h => (hyD (hi.mp h)).elim,
    fun _ => sub_pos.mp ((div_pos_iff_of_pos_right hj).mp hh)⟩

lemma Sheet.close_sign (J : Sheet v S R) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
      ∀ u, SupLE d (u-R d D t) (t^(1+ρ)) → ProfileSign d D u := by
  suffices hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
      ∀ u, SupLE d (u-R d D t) (t^(1+ρ)) → ∀ x ∈ d.surface, RightSign d D u x by
    filter_upwards [hh] with t ht d hp D hD u hu
    exact ⟨fun x hx => (ht d hp D hD u hu x (hD.1 hx)).1 hx,
      fun x hx => (ht d hp D hD u hu x hx.1).2 hx.2⟩
  by_contra! he
  obtain ⟨h,ht,ha⟩ := exists_seq_forall_of_frequently he
  choose P hp Λ hl A hm a hy hn using ha
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨σ,hσ,d,H⟩ := flow J.book.smooth hp
  have hs' : Tendsto σ U atTop := hσ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have hc : ∀ᶠ i in U, (a ∘ σ) i ∈ ((P ∘ σ) i).surface := Eventually.of_forall fun _ => hy _
  obtain ⟨y,hy',hb⟩ := H.surface hc
  have V : View U (P ∘ σ) d (a ∘ σ) (h ∘ σ) y := ⟨H,hc,hb,hy',ht.comp hs'⟩
  obtain ⟨i,hi⟩ := (J.right (A := A ∘ σ) (Λ := Λ ∘ σ) V
    (.of_forall fun i => ⟨hp (σ i),hl (σ i)⟩) hρ (.of_forall fun i => hm (σ i))).exists
  exact hn (σ i) hi

end Corner.Roam
