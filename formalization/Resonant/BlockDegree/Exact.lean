module
public import Resonant.BlockDegree.Strong

@[expose] public noncomputable section
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}
open BandRank (box Models)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {Y : Cylinder} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

def diag (G : E k [×4]→L[ℝ] ℝ) (x : E k) := G (fun _ => x)

lemma diag_fourth (G : E k [×4]→L[ℝ] ℝ) : Fourth (diag G) := by
  refine ⟨G.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id),fun s x => ?_⟩
  unfold diag
  rw [G.map_smul_univ (fun _ => s) (fun _ => x),Fin.prod_const,smul_eq_mul,mul_comm]

lemma of_lower {U : Fin k → Packet 1}
    (P : Packets.System v (single Y) h) (he : MFrame v (single Y) h A U)
    (hh : 0 < h) (hz : (0:ℝ) ∈ A) (hε : 0 ≤ ε)
    (h₃ : ∀ x : E k, ‖x‖ ≤ 1 → ∀ j, ModelCoefficients v (single Y) h U x j → |j 3| ≤ ε)
    (h₄ : ∀ x : E k, ‖x‖ = 1 → ∀ j, ModelCoefficients v (single Y) h U x j →
      h^(9:ℝ) ≤ 4*j 4) : Ready v Y h A ε := by
  have hn : Packets.CoversNull v (single Y) h A := fun _ _ => hz
  let G := PacketMaps.terms P he hn 4
  refine ⟨k,U,diag G,he,positive (diag_fourth G) (Real.rpow_pos_of_pos hh _) (fun x hx =>
    h₄ x hx _ (PacketMaps.coefficients P he hn x)),fun x hx j hj => ⟨h₃ _ hx _ hj,?_⟩⟩
  have hu : j 4 = diag G x :=
    PacketMaps.agree P he hn hj (PacketMaps.coefficients P he hn x) 4 le_rfl
  rwa [hu, sub_self,abs_zero]

lemma empty (P : Packets.System v (single Y) h) (hh : 0 < h)
    (hz : (0:ℝ) ∈ A) (hε : 0 ≤ ε)
    (hn : ∀ a ∈ A, ∀ u, ¬ MMode v (single Y) h a u) : Ready v Y h A ε := by
  have hc : MCount v (single Y) h A 0 := by
    refine ⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
    rintro n ⟨d,e,he,_⟩
    by_contra! h
    exact hn _ (he ⟨0,h⟩).1 _ (he ⟨0,h⟩).2
  obtain ⟨U,he,_⟩ := PacketFrame.basis P hc
  refine of_lower P he hh hz hε (fun x _ j hj => ?_) (fun x hx => ?_)
  · rw [hj.2.2.2.1]
    simpa [packetSum,packetPair,bracket,cylInt] using hε
  have he : x = 0 := Subsingleton.elim _ _
  simp [he] at hx

end Corner.BlockDegree
