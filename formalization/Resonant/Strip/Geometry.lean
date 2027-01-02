module
public import Resonant.Strip.Uniform

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field} {H : Frame M}


def radius (M : Cylinder) (h : ℝ) (p : Plane) := h * M.a p.2 * p.1
def loc (M : Cylinder) (h : ℝ) (p : Plane) := (radius M h p,p.2)
def InBand (h : ℝ) (p : Plane) := |p.1| ≤ 2*Rlog h
def valB (M : Cylinder) (h : ℝ) (p : Plane) := M.b (radius M h p) p.2
def valC (M : Cylinder) (h : ℝ) (p : Plane) := M.c (radius M h p) p.2
def valU (M : Cylinder) (h : ℝ) (p : Plane) := M.U (radius M h p) p.2
def pot (M : Cylinder) (h : ℝ) (p : Plane) := M.potential h p.1 p.2

structure Valid (M : Cylinder) (h : ℝ) : Prop extends Frame M where
  hp : 0 < h
  log : 0 < Rlog h
  bpos : ∀ p, InBand h p → 0 < valB M h p
  cpos : ∀ p, InBand h p → 0 < valC M h p
  potPer : ∀ z, |z| ≤ 2*Rlog h → Function.Periodic (M.potential h z) period
  potDiff : ∀ p, InBand h p → ContDiffAt ℝ ∞ (pot M h) p

lemma valid (hm : ModelSmooth M) : ∀ᶠ h in 𝓝[>] (0:ℝ), Valid M h := by
  have H := frame hm
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp H.near
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hm
  filter_upwards [self_mem_nhdsWithin,log_pos,shrink.eventually (gt_mem_nhds hδ),ht]
    with h hh hl hsmall ht'
  have hp : 0 < h := hh
  have hbc (p : Plane) (k : InBand h p) : 0 < valB M h p ∧ 0 < valC M h p := by
    have hk : h*p.1 ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left k hp.le).trans_lt hsmall
    have hbg := hb hk p.2
    rwa [valB,valC,radius,mul_right_comm]
  refine ⟨H,hp,hl,fun p k => (hbc p k).1,fun p k => (hbc p k).2,
    fun z hz => (ht' z hz).1,fun p hk => ?_⟩
  exact ((ht' p.1 hk).2 p.2).comp p
    (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))

lemma Valid.inside (H : Valid M h) (x : ℝ) : InBand h (0,x) := by
  simpa [InBand] using H.log.le

lemma Valid.sw (H : Valid M h) (z : ℝ) : 0 ≤ switch M h z ∧ switch M h z ≤ 1 := H.range _

lemma Valid.off (H : Valid M h) (hz : 2*Rlog h ≤ |z|) : switch M h z = 0 := by
  by_contra he
  have hs := H.cut.2.2.2 (subset_tsupport _ (show z/Rlog h ∈ Function.support M.cutoff from he))
  have hk : |z/Rlog h| < 2 := abs_lt.mpr hs
  rw [abs_div,abs_of_pos H.log] at hk
  exact hz.not_gt ((div_lt_iff₀ H.log).mp hk)


end Corner.Strip
