module
public import Resonant.Branches.Crossing
public import Resonant.Branches.Local

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

def physicalGraph (U : Family N) (h : ℝ) (W : ℝ × ℝ → Field N) (z : ℝ × ℝ) :=
  lift U (timeH h z.1) (field W h z.1 z.2)

lemma graph_joint {z : E N} (hp : GraphPoint B U j h a F W t x) (hz : z ∈ B.d.closed) :
    ContDiffAt ℝ ∞ (Function.uncurry (physicalGraph U h W)) ((t,x),z) := by
  have hh : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × E N => timeH h p.1.1) ((t,x),z) :=
    (time_smooth _).contDiffAt.comp _ contDiffAt_fst.fst
  have hu := (hp.sec.reg.smooth z hz).comp
    (f := fun p : (ℝ × ℝ) × E N => (timeH h p.1.1,p.2)) ((t,x),z) (hh.prodMk contDiffAt_snd)
  have hw := (hp.repr.self_of_nhds.2 z hz).comp
    (f := fun p : (ℝ × ℝ) × E N => ((timeH h p.1.1,p.1.2),p.2))
    ((t,x),z) ((hh.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)
  exact hu.add (hh.mul hw)

def offsetAt (B : Base N) (F U : Family N) (h t : ℝ) :=
  observe B F (U ∘ timeH h) t

lemma offset_eq (hp : GraphPoint B U j h a F W t x) :
    Pairing B.d (F t) (physicalGraph U h W (t,x)) =
      offsetAt B F U h t + timeH h t * x := by
  have hv := LogBounds.ref_real hp.sec.reg
  change Pairing B.d (F t) (U (timeH h t) + timeH h t • field W h t x) =
    Pairing B.d (F t) (U (timeH h t)) + timeH h t*x
  rw [← pair_rep hp.vec (hv.add (hp.rep.smul _)),map_add,map_smul,smul_eq_mul,
    hp.sec.pair_eq hp.good,pair_rep hp.vec hv]

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma zero_graph (ht : |t| ≤ h^q) : GraphPoint B U j h ((h^K)^4) F W t 0 :=
  s.data.graph ht ((abs_zero (α := ℝ)).le.trans (Real.rpow_nonneg s.size.pos.le _))

lemma offset_smooth (ht : |t| < h^q) : ContDiffAt ℝ ∞ (offsetAt B F U h) t := by
  apply obs_reg
  filter_upwards [continuousAt_id.abs.eventually (Iic_mem_nhds ht)] with u hu
  have hp := s.zero_graph hu
  refine ⟨hp.joint,fun z hz => ?_⟩
  exact (hp.sec.reg.smooth z hz).comp (f := fun p : ℝ × E N => (timeH h p.1,p.2))
    (u,z) (((time_smooth h).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma inside (ht : |t| ≤ h^q) (hy : |y| ≤ h^β) :
    |inverseY B U j h (h^K) t y| < h^T ∧
      coord B U j h (h^K) t (inverseY B U j h (h^K) t y) = y ∧
      ContDiffAt ℝ ∞ (Function.uncurry (inverseY B U j h (h^K))) (t,y) := by
  have hd := s.data.domain ht
  have hl := hd.line y hy
  have hr := s.data.reg t ht
  refine ⟨hl.preimage,hl.recover hd.horizontal hd.vertical,?_⟩
  exact ScalarModel.back_reg (p := params B U j h (h^K) ∘ Prod.fst)
    (s := spanY B U j h (h^K) ∘ Prod.fst) (q := Prod.snd) (a := (h^K)^5)
    hl.real.inv (hr.1.comp (t,y) contDiffAt_fst) (hr.2.comp (t,y) contDiffAt_fst)
    hd.vertical contDiffAt_snd

lemma lift_smooth (ht : |t| ≤ h^q) (hy : |y| ≤ h^β) (z : E N) (hz : z ∈ B.d.closed) :
    let χ := localChart B U j h K F W
    ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × E N => χ.u a.1.1 a.1.2 a.2) ((t,y),z) := by
  have hs := s.inside ht hy
  exact (graph_joint (s.data.graph ht hs.1.le) hz).comp (f := fun a : (ℝ × ℝ) × E N =>
    ((a.1.1,inverseY B U j h (h^K) a.1.1 a.1.2),a.2)) ((t,y),z)
      ((contDiffAt_fst.fst.prodMk (hs.2.2.comp ((t,y),z) contDiffAt_fst)).prodMk contDiffAt_snd)

end Local

end Corner.Turning
