using System;
class Program {
    static void Main(string[] args) { if(args.Length!=3) throw new Exception("n s N required"); Console.Write(CycleAudit.Run(int.Parse(args[0]),int.Parse(args[1]),int.Parse(args[2]))); }
}
