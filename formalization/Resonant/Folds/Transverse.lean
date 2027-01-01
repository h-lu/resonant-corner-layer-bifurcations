module
public import Resonant.Folds.Augmented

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


structure Patch (z : X B) (U : Set (E N)) : Prop where
  op : IsOpen U
  sub : U ⊆ B.d.Ω
  ne : U.Nonempty
  nz : ∀ x : B.d.closed, ↑x ∈ U → (gap B+z) x ≠ 0

lemma patch (hK : TestBall B.d K) (hg : g ∈ Changes B.d K) :
    Patch (restricted B hg.1) (interior K) := by
  refine ⟨isOpen_interior,fun _ hx => (hK.2 (interior_subset hx)).1,?_,?_⟩
  · obtain ⟨x,r,hr,he⟩ := hK.1
    rw [he]
    exact ⟨x,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr)⟩
  · intro x hx hn
    have h := hg.2.2 x x.2 x (interior_subset hx)
    change B.d.q x + g x = 0 at hn
    rw [show g x = -B.d.q x by linarith,abs_neg] at h
    linarith [abs_nonneg (B.d.q x)]

lemma zero_pair (ha : 0 < a) (hu : FirstOrder u) (hv : L a u v = 0) (hn : v ≠ 0)
    (hU : Patch z U) (l j : X B →L[ℝ] ℝ)
    (hz : ∀ w, Test B U w → l (S B ((gap B+z)*w)) = 0)
    (h1 : ∀ w, l (L a u w) + 2*j (S B (v*w)) = 0)
    (h2 : ∀ w, j (L a u w) = 0) : (∀ x, l x = 0) ∧ (∀ x, j x = 0) := by
  have ht : ∀ t : X B, Supported U t → l (S B t) = 0 := fun _ h =>
    cancel_gap hU.sub hU.nz (fun t => l (S B t)) (l.continuous.comp (S B).continuous) hz h
  obtain ⟨r,hr,hr'⟩ := annihilator ha j.toLinearMap h2
  change ∀ x, j x = _ at hr'
  have hj : ∀ x, j x = 0 := by
    have he : r = 0 := by
      apply vanish_product ha hu hv hr hU.op hU.sub hU.ne hn
      apply detect hU.sub hU.op
      intro w hw
      obtain ⟨t,ht',h⟩ := test_L hU.sub hw a u
      have hb := h1 w
      rw [h,ht t ht',zero_add,hr',covector_S hr,← pair_mul] at hb
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left two_ne_zero)).resolve_left ha.ne'
    simp [hr',he,covector]
  obtain ⟨s,hs,hs'⟩ := annihilator ha l.toLinearMap (u := u)
    (fun w => by simpa [hj] using h1 w)
  change ∀ x, l x = _ at hs'
  have he : s = 0 := by
    apply vanish ha hu hs hU.op hU.sub hU.ne
    apply detect hU.sub hU.op
    intro w hw
    have hh := ht w hw.supported
    rw [hs',covector_S hs] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha.ne'
  exact ⟨by simp [hs',he,covector],hj⟩

lemma decompose (l : Y B →L[ℝ] ℝ) :
    ∃ (c : ℝ) (j k : X B →L[ℝ] ℝ), ∀ b w r, l (b,w,r) = b*c + j w + k r := by
  let e := ContinuousLinearMap.inr ℝ ℝ (X B × X B)
  refine ⟨l (1,0,0),l.comp (e.comp (ContinuousLinearMap.inl ℝ _ _)),
    l.comp (e.comp (ContinuousLinearMap.inr ℝ _ _)),fun b w r => ?_⟩
  change l (b,w,r) = b * l (1,0,0) + l (0,w,0) + l (0,0,r)
  rw [← smul_eq_mul,← map_smul,← map_add,← map_add]
  simp

lemma transverse (hp : root z (a,u,v)) (hU : Patch z U) (l : Y B →L[ℝ] ℝ)
    (hl : ∀ y, l (Jaug z (a,u,v) y) = 0)
    (hd : ∀ t, Test B U t → l (0,-((2:ℝ) • S B ((gap B+z)*t)),0) = 0) :
    ∀ y, l y = 0 := by
  obtain ⟨c,j,k,he⟩ := decompose l
  obtain ⟨ha,hn,hu,hv⟩ := (root_iff ..).mp hp
  have hc : c = 0 := by
    have h := hl (0,0,v)
    simp [Jaug_apply,he,hn,hv] at h
    exact h
  have hz (w) (hw : Test B U w) : j (S B ((gap B+z)*w)) = 0 := by
    simpa [he,hc] using hd w hw
  have h1 (w) : j (L a u w) + 2*k (S B (v*w)) = 0 := by
    simpa [he,hc,Jaug_apply] using hl (0,w,0)
  have h2 (w) : k (L a u w) = 0 := by simpa [he,hc,Jaug_apply] using hl (0,0,w)
  obtain ⟨h3,h4⟩ := zero_pair ha (eqn_first ha hu) hv hp.ne hU j k hz h1 h2
  rintro ⟨b,w,r⟩
  simp [he,hc,h3,h4]


end Corner.Folds

