module
public import Resonant.Folds.Allowed

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


variable {R : ℝ}
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 140000 in
lemma dense_stage (hK : TestBall B.d K) (hR : 0 < R) (hf : f ∈ Changes B.d K)
    (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ stage B K R, Close B.d l ε g f := by
  let c : Jets B K l := variation (B := B) l hf.1 hf.2.1
  have ha : restricted B hf.1 ∈ allowed B K := (allowed_iff hf.1).mpr hf.2.2
  obtain ⟨d,hd,hj,h⟩ := lift_good (Z := Jets B K l) (π := forget B K l) (c := c)
    (covers_forget B K l) hK hR ha hε
  obtain ⟨g,hg,hg',hg''⟩ := d.2
  have he : restricted B hg = forget B K l d := congrArg Prod.fst hg''
  rw [← he] at hd hj
  refine ⟨g,⟨⟨hg,hg',(allowed_iff hg).mp hd⟩,hj⟩,close_graph hg hf.1 ?_⟩
  rw [hg'']
  exact h

def radius (i : ℕ) : ℝ := (i:ℝ)+1
lemma radius_pos (i : ℕ) : 0 < radius i := by unfold radius; positivity

def allStages (z : X B) := ∀ i, joint (radius i) z

lemma generic_of_joint {P : Field N → Prop} (hK : TestBall B.d K)
    (h : ∀ f, ∀ hf : f ∈ Changes B.d K, allStages (restricted B hf.1) → P f) :
    Generic B.d (Changes B.d K) P := by
  refine ⟨fun i => stage B K (radius i),fun i =>
    ⟨fun _ hx => hx.choose,fun _ => open_stage (radius_pos i),
      fun _ hf l _ => dense_stage hK (radius_pos i) hf l⟩,fun f hf hs => ?_⟩
  exact h f hf (fun i => (hs i).choose_spec)

lemma eventually_box (hp : root z p) : ∀ᶠ i in atTop, p ∈ box (radius i) z := by
  have h : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop p.1⁻¹),
    h.eventually (eventually_ge_atTop p.1),h.eventually (eventually_ge_atTop ‖p.2.1‖)]
    with i h1 h2 h3
  exact ⟨hp,⟨(inv_le_comm₀ (radius_pos i) hp.pos).mpr h1,h2⟩,h3⟩

lemma allStages.reg (hz : allStages z) (hp : root z p) : reg z p := by
  obtain ⟨i,h⟩ := (eventually_box hp).exists
  exact (hz i).regular h

lemma allStages.unique (hz : allStages z) (hp : root z p) (hp' : root z p')
    (he : p.1 = p'.1) : p.2.1 = p'.2.1 := by
  by_contra hn
  have h : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨i,hi,hi',hR⟩ := ((eventually_box hp).and ((eventually_box hp').and
    (h.eventually (eventually_ge_atTop ‖p.2.1-p'.2.1‖⁻¹)))).exists
  have ht : (p,p') ∈ twins (radius i) z :=
    ⟨hi,hi',he,(inv_le_comm₀ (radius_pos i) (norm_sub_pos_iff.mpr hn)).mpr hR⟩
  rw [(hz i).no_twins] at ht
  exact ht


end Corner.Folds

