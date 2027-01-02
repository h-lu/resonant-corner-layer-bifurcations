module
public import Resonant.Zoom.Peak

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

open Nonlinear Up

lemma uniform {Y : Type} [TopologicalSpace Y] {S : Set Y} (h : IsCompact S) {P : ι → Y → Prop}
    (hp : ∀ y ∈ S, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) : ∀ᶠ i in l, ∀ y ∈ S, P i y := by
  simp only [← eventually_iSup,← h.prod_nhdsSet_eq_biSup] at hp
  exact hp.curry.mono fun _ i => i.self_of_nhdsSet

lemma small_oscillation (hr : 0 < r)
    (hs : ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 f y)
    (hb : ∀ y ∈ closedBall x r, |f y| < a*r^2/2) :
    ∃ y ∈ closedBall x r, Lap f y ≤ a*(2*N) := by
  let p := fun z : E N => a*‖-x+z‖^2
  have hp : ContDiff ℝ 2 p := contDiff_const.mul ((contDiff_const.add contDiff_id).norm_sq ℝ)
  have hc : ContinuousOn (f-p) (closedBall x r) := fun y hy =>
    ((hs _ hy).sub hp.contDiffAt).continuousAt.continuousWithinAt
  have hx := mem_closedBall_self (x := x) hr.le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨_,hx⟩ hc
  have ht : dist y x < r := by
    apply (mem_closedBall.mp hy).lt_of_ne
    intro he
    have hh : f x ≤ f y - a * r^2 := by
      simpa only [Pi.sub_apply,p,neg_add_cancel,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,mul_zero,sub_zero,neg_add_eq_sub,← dist_eq_norm,dist_self,he]
        using (show (f-p) x ≤ (f-p) y from hm hx)
    linarith only [(abs_lt.mp (hb x hx)).1,(abs_lt.mp (hb y hy)).2,hh]
  have hl := lap_nonpos ((hs _ hy).sub hp.contDiffAt)
    (hm.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball.mpr ht)))
  have he : Lap p y = a * (2*N) := by
    unfold p
    rw [lap_mul (f := fun z => ‖-x+z‖^2) a (x := y)
      ((contDiffAt_const.add contDiffAt_id).norm_sq ℝ)]
    exact congrArg (a * ·) ((lap_translate (fun z => ‖z‖^2) (-x) y).trans (lap_norm2 _))
  have hf : Lap (f-p) y = Lap f y - Lap p y := (hs _ hy).laplacian_sub hp.contDiffAt
  change Lap (f-p) y ≤ 0 at hl
  rw [hf,he] at hl
  exact ⟨y,hy,sub_nonpos.mp hl⟩
lemma lap_le [l.NeBot] {F : ι → Field N}
    (hz : ∀ y, Tendsto (Function.uncurry F) (l ×ˢ 𝓝 y) (𝓝 0))
    (hr : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (F z.1) z.2)
    (ht : Tendsto (fun z => Lap (F z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 c)) : c ≤ 0 := by
  by_contra! h
  have hd : 0 < 2*(N:ℝ)+1 := by positivity
  let a := c/(2*N+1)
  have ha : 0 < a := div_pos h hd
  have hb : a*(2*N) < c := by
    linarith only [ha,show a * (2*N+1) = c from div_mul_cancel₀ _ hd.ne']
  obtain ⟨I,hI,S,hS,hi⟩ := mem_prod_iff.mp (hr.and (ht.eventually (lt_mem_nhds hb)))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  have he : ∀ᶠ i in l, ∀ y ∈ closedBall x r, |F i y| < a*r^2/2 := by
    apply uniform (isCompact_closedBall ..)
    intro y _
    exact (hz y).abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  obtain ⟨i,hi',h⟩ := ((eventually_mem_set.mpr hI).and he).exists
  have hh (y) (hy : y ∈ closedBall x r) := hi (show (i,y) ∈ I ×ˢ S from ⟨hi',hb hy⟩)
  obtain ⟨y,hy,hl⟩ := small_oscillation hr (fun y hy => (hh _ hy).1) h
  exact (show a*(2*N) < Lap (F i) y from (hh y hy).2).not_ge hl

lemma lap_limit [l.NeBot] {F : ι → Field N} (hf : ContDiff ℝ 2 f)
    (hz : ∀ y, Tendsto (Function.uncurry F) (l ×ˢ 𝓝 y) (𝓝 (f y)))
    (hr : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (F z.1) z.2)
    (ht : Tendsto (fun z => Lap (F z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 c)) : Lap f x = c := by
  have hc := (lap_contAt (hf.contDiffAt (x := x))).tendsto.comp
    (tendsto_snd (f := l))
  apply le_antisymm
  · apply sub_nonpos.mp
    refine lap_le (F := fun i => f - F i) (x := x) (l := l) (fun y => ?_)
      (hr.mono fun _ hs => hf.contDiffAt.sub hs) ((hc.sub ht).congr'
        (hr.mono fun _ hs => (hf.contDiffAt.laplacian_sub hs).symm))
    simpa only [sub_self] using! ((hf.continuous.tendsto y).comp
      (tendsto_snd (f := l))).sub (hz y)
  · apply sub_nonpos.mp
    refine lap_le (F := fun i => F i - f) (x := x) (l := l) (fun y => ?_)
      (hr.mono fun _ hs => hs.sub hf.contDiffAt) ((ht.sub hc).congr'
        (hr.mono fun _ hs => (hs.laplacian_sub hf.contDiffAt).symm))
    simpa only [sub_self] using! (hz y).sub ((hf.continuous.tendsto y).comp
      (tendsto_snd (f := l)))
end Corner.Locality
